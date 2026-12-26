import Cleap.Bridge.M21Client
import Cleap.Bridge.M34Split
import Cleap.Bridge.M51Retire

/-!
# The measurement of step M51 (doc/TASK-LEAN-AFTER-654.md, M51)

`m51 FILE WAY FACTS ARCHIVE` runs the finder of `M51Retire` on each request of FILE, on the rows that Lean builds from the original term, with 8 rounds and
2,000 simplex steps. WAY is what retires facts: `off`, `dominance`, `evict`, or `both`. `m51 FILE m41 FACTS 0` runs step M41's finder. The files have the form
of `scripts/m30/cases.py`.

A line of the output: the name, the value, the reply, rounds, simplex steps, microseconds, then of the state at the end the active facts, the most there were,
the lines of the archive, the facts that came, those that a new one pushed out and the evicted ones (or `-`), then the lines of the derivation and the rows
named in them, and the evidence: a derivation in the text of step M23, a point, or the reason of the stop. The state at the end is checked as the theorem
`rounds_good` says, outside the time.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round
open Cleap.Bridge

namespace M51Measure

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
  return (r, (t1 - t0) / 1000)
where
  @[noinline] force {α : Type} (f : Unit → α) : IO α := pure (f ())

def showFinder : Cleap.Bridge.M30Bound.Stop → String
  | .closed => "closed"
  | .rounds => "rounds"
  | .pivots => "pivots"
  | .facts => "facts"
  | .refused w => s!"refused {reprStr w}"

/-- Step M41's finder, or this step's. -/
inductive Way where
  | m41 (lim : M41Pair.Limits)
  | m51 (lim : M51Retire.Limits)

def showReply {n : Nat} {gs : List Con} : M30Bound.Reply n gs → String × String × String
  | .excluded D _ => ("excluded", s!"{D.lines.length},{(M34Split.Tree.leaf D).size.uses}", showDerivation D)
  | .point y .. => ("point", "-", toString y)
  | .stopped w => ("stopped", "-", showFinder w)

def showState (st : M51Retire.State) : String :=
  ",".intercalate ([st.facts.length, st.peak, st.lines.length, st.added, st.dominated, st.evicted].map toString)

def run (way : Way) (r : Request) : IO Unit := do
  let e := query r.unknowns r.guards
  let (n, gs) := match r.value with
    | some v => valueSystem .nil e (.ofNat v)
    | none => system (numIx .nil) 0 e
  let text := match r.value with
    | some v => textRows r.unknowns r.guards v
    | none => r.guards.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩
  unless n = r.unknowns ∧ gs = text do throw (.userError s!"{r.name}: other rows")
  let ((word, size, text), w, state, t) ← match way with
    | .m41 lim => do
      let ((reply, w), t) ← timed fun _ => M41Pair.find lim n gs
      pure (showReply reply, w, "-", t)
    | .m51 lim => do
      let ((found, w, last), t) ← timed fun _ => M51Retire.find lim n gs
      if let some st := last then
        unless firstWrong n gs st.lines 0 st.lines = none ∧
            st.facts.all (fun f => (M23Round.find n gs st.lines st.lines.length f.src).toOption = some f.row) do
          throw (.userError s!"{r.name}: the archive is not in order")
      pure (match found with | .replied reply => showReply reply | .archive => ("stopped", "-", "archive"), w, (last.map showState).getD "-", t)
  IO.println ("\t".intercalate [r.name, (r.value.map toString).getD "any", word, toString w.rounds, toString w.pivots, toString t, state, size, text])

end M51Measure

def main (args : List String) : IO Unit := do
  let [file, way, facts, archive] := args | throw (.userError "m51 FILE off|dominance|evict|both|m41 FACTS ARCHIVE")
  let facts ← IO.ofExcept (M51Measure.number facts)
  let archive ← IO.ofExcept (M51Measure.number archive)
  let way ← match way with
    | "off" => pure (.m51 { facts, archive, dominance := false, evict := false })
    | "dominance" => pure (.m51 { facts, archive, evict := false })
    | "evict" => pure (.m51 { facts, archive, dominance := false })
    | "both" => pure (.m51 { facts, archive })
    | "m41" => pure (.m41 { facts })
    | _ => throw (.userError s!"not a way: {way}")
  for r in ← M51Measure.requests file do M51Measure.run way r
