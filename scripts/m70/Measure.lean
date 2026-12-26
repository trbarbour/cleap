import Cleap.Bridge.M21Client
import Cleap.Bridge.M46Allow
import Cleap.Bridge.M70Probe

/-!
# The measurement of step M70 (doc/TASK-LEAN-AFTER-726.md, M70)

`m70 FILE WAY…` runs each way on all requests of FILE, one way after another, on the rows that Lean builds from the original term. A way is `finder`, `chain`, `plain`, a number of steps `P`,
`P+chain` or `P+finder`, as `PROTOCOL.md` says. A line of the output: the name, the way, the reply, simplex steps, nanoseconds, who gave the reply (`probe`, or the end of the
chain, or `finder`), and the evidence: a derivation in the text of step M23 or a point, or the reason of a stop. After a chain a derivation is about its last rows, and `chain`
stands in its place. A point is lifted to the original unknowns.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Reply)
open Cleap.Bridge

namespace M70Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Row := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

def showSrc : Src → String
  | .row i => s!"r{i}"
  | .line i => s!"l{i}"
  | .unknown j => s!"u{j}"

def showLine (l : Line) : String :=
  let how := match l.how with
    | .sum ps => "+".intercalate (ps.map fun (p : Int × Src) => s!"{p.1}{showSrc p.2}")
    | .div d s => s!"/{d}{showSrc s}"
  s!"{how}={",".intercalate (l.says.1.map toString)}:{l.says.2}"

def showDerivation (D : Derivation) : String := ";".intercalate (D.lines.map showLine ++ [s!"!{showSrc D.last}"])

structure Request where
  name : String
  /-- Without a number, any value is asked for. -/
  value : Option Nat
  unknowns : Nat
  guards : Guards

def readRequest (s : String) : Except String Request := do
  let [name, value, n, rows] := s.splitOn "\t" | throw s
  return ⟨name, ← if value == "any" then pure none else some <$> number value, ← number n, ← (rows.splitOn ";").mapM readRow⟩

def requests (file : String) : IO (Array Request) := do
  (← IO.FS.lines file).mapM fun s => IO.ofExcept (readRequest s)

/-! ## The run -/

@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, t1 - t0)
where
  @[noinline] force {α : Type} (f : Unit → α) : IO α := pure (f ())

def showFinder : Cleap.Bridge.M30Bound.Stop → String
  | .closed => "closed"
  | .rounds => "rounds"
  | .pivots => "pivots"
  | .facts => "facts"
  | .refused w => s!"refused {reprStr w}"

def showReply {n : Nat} {gs : List Con} : Reply n gs → String × String
  | .excluded D _ => ("excluded", showDerivation D)
  | .point y .. => ("point", toString y)
  | .stopped w => ("stopped", showFinder w)

/-- The rows, as the term gives them. They must be those of the file. -/
def rowsOf (r : Request) : IO (Nat × List Con) := do
  let e := query r.unknowns r.guards
  let (n, gs) := match r.value with
    | some v => valueSystem .nil e (.ofNat v)
    | none => system (numIx .nil) 0 e
  let text := match r.value with
    | some v => textRows r.unknowns r.guards v
    | none => r.guards.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩
  unless n = r.unknowns ∧ gs = text do throw (.userError s!"{r.name}: other rows")
  return (n, gs)

/-- What a way says. -/
structure Said where
  reply : String
  steps : Nat
  who : String
  evidence : String

def finder (steps n : Nat) (gs : List Con) : (String × String) × Nat × Option (List Nat) :=
  let (r, w) := M46Allow.find { pivots := steps } n gs
  match r with
  | .replied (.point y h k) => (showReply (.point (gs := gs) y h k), w.pivots, some y)
  | .replied r => (showReply r, w.pivots, none)
  | .short m why => (("stopped", s!"short {showSrc m.fact}/{m.divisor} {showFinder why}"), w.pivots, none)

def endName {m : Nat} {rows : List Row} : M53Mixed.End m rows → String
  | .complete => "complete"
  | .residual .. => "residual"
  | .wide .. => "wide"
  | .absent .. => "absent"

def chain (steps n : Nat) (gs : List Con) : Said :=
  let o := M53Mixed.run 100 n ((List.range n).drop 1) (M25Box.rowsOf gs)
  let (r, used, y) := finder steps o.m (M29Range.consOf o.out)
  let evidence := match y with
    | some y => toString (o.chain.lift y)
    | none => if r.1 = "excluded" then "chain" else r.2
  ⟨r.1, used, endName o.fin, evidence⟩

def whole (steps n : Nat) (gs : List Con) : Said := let (r, used, _) := finder steps n gs; ⟨r.1, used, "finder", r.2⟩

def probe (divide : Bool) (steps n : Nat) (gs : List Con) : Said :=
  let (r, used) := M70Probe.probe divide steps n gs
  let r := showReply r
  ⟨r.1, used, "probe", r.2⟩

def orElse (p : Said) (next : Nat → Said) : Said :=
  if p.reply = "stopped" then let q := next (1000 - p.steps); { q with steps := p.steps + q.steps } else p

def way (s : String) (n : Nat) (gs : List Con) : Except String Said :=
  match s.splitOn "+" with
  | ["finder"] => .ok (whole 1000 n gs)
  | ["chain"] => .ok (chain 1000 n gs)
  | ["plain"] => .ok (probe false 1000 n gs)
  | [p] => (number p).map fun p => probe true p n gs
  | [p, "chain"] => (number p).map fun p => orElse (probe true p n gs) fun left => chain left n gs
  | [p, "finder"] => (number p).map fun p => orElse (probe true p n gs) fun left => whole left n gs
  | _ => .error s

end M70Measure

open M70Measure in
def main (args : List String) : IO Unit := do
  let file :: ways := args | throw (.userError "m70 FILE WAY…")
  let rs ← (← requests file).mapM fun r => return (r, ← rowsOf r)
  for w in ways do
    for (r, n, gs) in rs do
      let (said, t) ← timed fun _ => way w n gs
      let s ← IO.ofExcept said
      IO.println ("\t".intercalate [r.name, w, s.reply, toString s.steps, toString t, s.who, s.evidence])
