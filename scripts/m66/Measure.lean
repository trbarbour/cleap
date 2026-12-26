import Cleap.Bridge.M21Client
import Cleap.Bridge.M66Find

/-!
# The measurement of step M66 (doc/TASK-LEAN-AFTER-726.md, M66)

`m66 FILE WAY` runs a finder on each request of FILE, on the rows that Lean builds from the original term. WAY is `old`, step M46's finder, or a number of bits, the
finder of `M66Find`. A line of the output: the name, the value, the reply, rounds, simplex steps, facts, divisors, microseconds, and the evidence: a derivation in
the text of step M23, a point, or the reason of the stop. `wide` stands in front where a sum was refused, `short` where a divisor was missed.

`m66 FILE sums` runs its own copy of step M46's loops, which looks at each sum, and stops if the reply isn't that of the finder. For each request that made a sum:
the name, the value, and for `bound`, `cut` and `clash` the number of sums and the most bits in the estimate, on the way to the sum, in the row that is left, and in
the simplex table. At the end, for each of the three, how often the estimate was too large by how many bits.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (State Tab Reply start tryPoint lowest push accept pruned)
open Cleap.Bridge

namespace M66Measure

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

def showReply {n : Nat} {gs : List Con} : Reply n gs → String × String
  | .excluded D _ => ("excluded", showDerivation D)
  | .point y .. => ("point", toString y)
  | .stopped w => ("stopped", showFinder w)

def showDivisor (m : M46Allow.Missed) : String := s!"{showSrc m.fact}/{m.divisor}"

def showPlace : M66Find.Place → String
  | .bound j => s!"bound{j}"
  | .cut d => s!"cut{d}"
  | .clash => "clash"

def showOld {n : Nat} {gs : List Con} : M46Allow.Found n gs → String × String
  | .replied r => showReply r
  | .short m w => ("stopped", s!"short {showDivisor m} {showFinder w}")

def showNew {n : Nat} {gs : List Con} : M66Find.Found n gs → String × String
  | .replied r => showReply r
  | .short m w => ("stopped", s!"short {showDivisor m} {showFinder w}")
  | .wide w m why => ("stopped", s!"wide {showPlace w.place}/{w.bits} {(m.map showDivisor).getD "-/"} {(why.map showFinder).getD "clash"}")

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

def run (way : Option Nat) (r : Request) : IO Unit := do
  let (n, gs) ← rowsOf r
  let ((reply, w), t) ← timed fun _ => match way with
    | none => let (r, w) := M46Allow.find {} n gs; (showOld r, w)
    | some bits => let (r, w) := M66Find.find { bits } n gs; (showNew r, w)
  IO.println ("\t".intercalate [r.name, (r.value.map toString).getD "any", reply.1, toString w.rounds, toString w.pivots, toString w.facts, toString w.divisors,
    toString t, reply.2])

/-! ## Each sum -/

open M66Width (size)

def rowBits (r : Row) : Nat := r.1.foldl (fun m c => max m (size c.natAbs)) (size r.2.natAbs)
def tabBits (t : Tab) : Nat := t.eqns.foldl (fun m r => max m (rowBits (r.entries, r.const))) (size t.den.natAbs)

/-- What was seen of the sums of one kind. -/
structure Seen where
  count : Nat := 0
  estimate : Nat := 0
  made : Nat := 0
  left : Nat := 0
  table : Nat := 0
  /-- How often the estimate was too large by each number of bits. -/
  over : Array Nat := .replicate 16 0

structure All where
  bound : Seen := {}
  cut : Seen := {}
  clash : Seen := {}

abbrev Look := StateT All IO

def Seen.with (s : Seen) (estimate made left table : Nat) : Seen :=
  ⟨s.count + 1, max s.estimate estimate, max s.made made, max s.left left, max s.table table, s.over.modify (min 15 (estimate - made)) (· + 1)⟩

/-- Looks at a sum that the finder is about to make. `State.add` makes none of one fact that is taken once, and `push`, which makes the last one, does. -/
def look (n : Nat) (gs : List Con) (lines : List Line) (place : M66Find.Place) (parts : List (Int × Src)) (divisor : Row → Nat) (table : Nat) : Look Unit := do
  match place, parts with
  | .clash, _ => pure ()
  | _, [(1, _)] => return
  | _, _ => pure ()
  let find := M23Round.find n gs lines lines.length
  let .ok sum := total n find parts | throw (.userError "no sum")
  let estimate := M66Find.needSum n gs lines parts
  let made := (M66Width.formed n find parts).foldl (fun m x => max m (size x.natAbs)) 0
  unless made ≤ estimate do throw (.userError s!"estimate {estimate}, made {made}")
  let left := rowBits (if divisor sum ≤ 1 then sum else divide (divisor sum) sum)
  modify fun a => match place with
    | .bound _ => { a with bound := a.bound.with estimate made left table }
    | .cut _ => { a with cut := a.cut.with estimate made left table }
    | .clash => { a with clash := a.clash.with estimate made left table }

def bounds (n : Nat) (gs : List Con) (limit : Nat) : List Nat → Nat → Tab → State → Look ((Reply n gs ⊕ State) × Nat)
  | [], fuel, _, st => return (.inr st, fuel)
  | j :: js, fuel, t, st => do
    let next := fun (t : Tab) (st : State) (fuel : Nat) => match (t.corner n).bind (tryPoint n gs) with
      | some r => return (.inl r, fuel)
      | none => bounds n gs limit js fuel t st
    match t.bound j fuel with
    | (.spent, fuel) => return (.inl (.stopped .pivots), fuel)
    | (.unbounded t, fuel) => next t st fuel
    | (.bounded t r, fuel) =>
      let divisor := fun (row : Row) => (row.1.getD j 0).toNat
      look n gs st.lines (.bound j) (lowest (t.parts r)) divisor (tabBits t)
      next t (st.add n gs limit (lowest (t.parts r)) divisor) fuel

def rounds (n : Nat) (gs : List Con) (limit : Nat) : (k fuel allow : Nat) → State → Look (Reply n gs)
  | 0, _, _, _ => return .stopped .rounds
  | k + 1, fuel, allow, st => do match (start n st.facts).settle fuel with
    | (.spent, _) => return .stopped .pivots
    | (.clash t r, _) =>
      let parts := lowest ((t.den, r.owner) :: t.parts r)
      look n gs st.lines .clash parts (fun _ => 1) (tabBits t)
      return match push n gs st.lines (.sum parts) with
        | some (lines, s, _) => accept n gs (pruned ⟨lines, s⟩)
        | none => .stopped (.refused none)
    | (.reached t, fuel) => match (t.corner n).bind (tryPoint n gs) with
      | some r => return r
      | none => match ← bounds n gs limit (List.range n) fuel t st with
        | (.inl r, _) => return r
        | (.inr st', fuel) =>
          let cuts := M46Allow.made st.facts allow
          let mut st' := st'
          for c in cuts do
            look n gs st'.lines (.cut c.2) c.1 (fun _ => c.2) 0
            st' := M46Allow.keep n gs limit st' c
          if st'.facts.length = st.facts.length then return .stopped (if st'.full then .facts else .closed)
          else rounds n gs limit k fuel (allow - cuts.length) st'

def sums (rs : Array Request) : IO Unit := do
  let mut every : All := {}
  let merge := fun (a b : Seen) => { a with count := a.count + b.count, over := a.over.zipWith (· + ·) b.over }
  for r in rs do
    let (n, gs) ← rowsOf r
    let (reply, a) ← (rounds n gs 60 8 1000 1000 (M46Allow.initial gs)).run {}
    let e := M46Allow.rounds n gs 60 8 1000 1000 none (M46Allow.initial gs)
    unless showReply reply = showReply e.reply do throw (.userError s!"{r.name}: {showReply reply} and {showReply e.reply}")
    every := ⟨merge every.bound a.bound, merge every.cut a.cut, merge every.clash a.clash⟩
    if a.bound.count + a.cut.count + a.clash.count > 0 then
      let show1 := fun (s : Seen) => ",".intercalate ([s.count, s.estimate, s.made, s.left, s.table].map toString)
      IO.println ("\t".intercalate [r.name, (r.value.map toString).getD "any", show1 a.bound, show1 a.cut, show1 a.clash])
  for (name, s) in [("bound", every.bound), ("cut", every.cut), ("clash", every.clash)] do
    IO.println ("\t".intercalate ["=", name, toString s.count, ",".intercalate (s.over.toList.map toString)])

end M66Measure

def main (args : List String) : IO Unit := do
  match args with
  | [file, "old"] => for r in ← M66Measure.requests file do M66Measure.run none r
  | [file, "sums"] => M66Measure.sums (← M66Measure.requests file)
  | [file, a] => for r in ← M66Measure.requests file do M66Measure.run (some (← IO.ofExcept (M66Measure.number a))) r
  | _ => throw (.userError "m66 FILE old|BITS, or m66 FILE sums")
