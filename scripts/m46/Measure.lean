import Cleap.Bridge.M21Client
import Cleap.Bridge.M46Allow

/-!
# The measurement of step M46 (doc/TASK-LEAN-AFTER-654.md, M46)

`m46 FILE WAY` runs a finder on each request of FILE, on the rows that Lean builds from the original term. WAY is `old`, step M30's finder, or an allowance, the
finder of `M46Allow`. A line of the output: the name, the value, the reply, rounds, simplex steps, facts, divisors (`-` for `old`), microseconds, and the evidence:
a derivation in the text of step M23, a point, or the reason of the stop, with `short` in front where a divisor was missed.

`m46 FILE sizes ALLOWANCE` gives the largest numbers instead: the name, the value, the reply, the bits in the tables of the simplex method and in the facts, and
the largest coefficient of the guards and of the facts. It has its own copies of step M30's loops, which keep the largest number, and stops if its reply isn't that of the finder.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (State Tab Eqn Reply Corner Best start tryPoint lowest push accept pruned)
open Cleap.Bridge

namespace M46Measure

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

def showFound {n : Nat} {gs : List Con} : M46Allow.Found n gs → String × String
  | .replied r => showReply r
  | .short m w => ("stopped", s!"short {showSrc m.fact}/{m.divisor} {showFinder w}")

def limits (divisors : Nat) : M46Allow.Limits := { rounds := 8, pivots := 1000, facts := 60, divisors }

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
  let ((reply, w, d), t) ← timed fun _ => match way with
    | none => let (r, w) := M30Bound.find (limits 0).old n gs; (showReply r, w, "-")
    | some a => let (r, w) := M46Allow.find (limits a) n gs; (showFound r, w.toWork, toString w.divisors)
  IO.println ("\t".intercalate [r.name, (r.value.map toString).getD "any", reply.1, toString w.rounds, toString w.pivots, toString w.facts, d, toString t, reply.2])

/-! ## The size of the numbers -/

def bits (z : Int) : Nat := if z = 0 then 0 else z.natAbs.log2 + 1
def rowBits (r : Row) : Nat := r.1.foldl (fun m c => max m (bits c)) (bits r.2)
def tabBits (t : Tab) : Nat := t.eqns.foldl (fun m r => max m (rowBits (r.entries, r.const))) (bits t.den)

/-- Step M30's `settle` and `bound`, step by step, with the largest table entry so far. One step has a new table, so a step of fuel at a time shows them all. -/
partial def settle (peak fuel : Nat) (t : Tab) : Corner × Nat × Nat :=
  match t.settle 0 with
  | (.spent, _) => if fuel = 0 then (.spent, 0, peak) else
    -- the next table is the one after one more step
    match stepSettle t with
    | some t => settle (max peak (tabBits t)) (fuel - 1) t
    | none => (.spent, 0, peak)
  | (c, _) => (c, fuel, peak)
where
  stepSettle (t : Tab) : Option Tab := do
    let bad := t.eqns.foldl (init := (none : Option Eqn)) fun best r =>
      if 0 ≤ r.const then best else match best with
      | some b => if M30Bound.Src.before r.owner b.owner then some r else best
      | none => some r
    let r ← bad
    let q ← t.enters r (· < 0)
    return t.pivot r q

partial def bound (j peak fuel : Nat) (t : Tab) : Best × Nat × Nat :=
  match t.bound j 0 with
  | (.spent, _) => if fuel = 0 then (.spent, 0, peak) else
    match stepBound t with
    | some t => bound j (max peak (tabBits t)) (fuel - 1) t
    | none => (.spent, 0, peak)
  | (b, _) => (b, fuel, peak)
where
  stepBound (t : Tab) : Option Tab := do
    let q ← match t.eqns.find? (·.owner == .unknown j) with
      | some r => t.enters r (· < 0)
      | none => t.columns.findIdx? (· == Src.unknown j)
    let leaves := t.eqns.foldl (init := (none : Option Eqn)) fun best r =>
      let x := r.entries.getD q 0
      if x ≤ 0 then best else match best with
      | none => some r
      | some b =>
        let y := b.entries.getD q 0
        if r.const * y < b.const * x || (r.const * y == b.const * x && M30Bound.Src.before r.owner b.owner) then some r else best
    return t.pivot (← leaves) q

def bounds (n : Nat) (gs : List Con) (limit : Nat) : List Nat → (peak fuel : Nat) → Tab → State → (Reply n gs ⊕ State) × Nat × Nat
  | [], peak, fuel, _, st => (.inr st, fuel, peak)
  | j :: js, peak, fuel, t, st =>
    let next := fun (t : Tab) (st : State) (peak fuel : Nat) => match (t.corner n).bind (tryPoint n gs) with
      | some r => (.inl r, fuel, peak)
      | none => bounds n gs limit js peak fuel t st
    match bound j peak fuel t with
    | (.spent, fuel, peak) => (.inl (.stopped .pivots), fuel, peak)
    | (.unbounded t, fuel, peak) => next t st peak fuel
    | (.bounded t r, fuel, peak) => next t (st.add n gs limit (lowest (t.parts r)) fun row => (row.1.getD j 0).toNat) peak fuel

structure Sizes where
  table : Nat
  facts : Nat
  coefficient : Nat

def Sizes.see (z : Sizes) (st : State) : Sizes :=
  { z with facts := st.facts.foldl (fun m (_, r) => max m (rowBits r)) z.facts,
           coefficient := st.facts.foldl (fun m (_, r) => max m (M46Allow.largest r)) z.coefficient }

def rounds (n : Nat) (gs : List Con) (limit : Nat) : (k fuel allow : Nat) → Sizes → State → Reply n gs × Sizes
  | 0, _, _, z, _ => (.stopped .rounds, z)
  | k + 1, fuel, allow, z, st =>
    let t := start n st.facts
    match settle (max z.table (tabBits t)) fuel t with
    | (.spent, _, p) => (.stopped .pivots, { z with table := p })
    | (.clash t r, _, p) => (match push n gs st.lines (.sum (lowest ((t.den, r.owner) :: t.parts r))) with
      | some (lines, s, _) => accept n gs (pruned ⟨lines, s⟩)
      | none => .stopped (.refused none), { z with table := p })
    | (.reached t, fuel, p) => match (t.corner n).bind (tryPoint n gs) with
      | some r => (r, { z with table := p })
      | none => match bounds n gs limit (List.range n) p fuel t st with
        | (.inl r, _, p) => (r, { z with table := p })
        | (.inr st', fuel, p) =>
          let (st', allow, _) := M46Allow.walk (M46Allow.keep n gs limit) st.facts allow st'
          let z := { z with table := p }.see st'
          if st'.facts.length = st.facts.length then (.stopped (if st'.full then .facts else .closed), z)
          else rounds n gs limit k fuel allow z st'

def sizes (allow : Nat) (r : Request) : IO Unit := do
  let (n, gs) ← rowsOf r
  let st := M46Allow.initial gs
  let guards := st.facts.foldl (fun m (_, r) => max m (M46Allow.largest r)) 0
  let (reply, z) := rounds n gs 60 8 1000 allow (Sizes.mk 0 0 0 |>.see st) st
  let e := M46Allow.rounds n gs 60 8 1000 allow none st
  unless showReply reply = showReply e.reply do throw (.userError s!"{r.name}: {showReply reply} and {showReply e.reply}")
  IO.println ("\t".intercalate [r.name, (r.value.map toString).getD "any", (showReply reply).1, toString z.table, toString z.facts, toString guards, toString z.coefficient])

end M46Measure

def main (args : List String) : IO Unit := do
  match args with
  | [file, "old"] => for r in ← M46Measure.requests file do M46Measure.run none r
  | [file, "sizes", a] => for r in ← M46Measure.requests file do M46Measure.sizes (← IO.ofExcept (M46Measure.number a)) r
  | [file, a] => for r in ← M46Measure.requests file do M46Measure.run (some (← IO.ofExcept (M46Measure.number a))) r
  | _ => throw (.userError "m46 FILE old|ALLOWANCE, or m46 FILE sizes ALLOWANCE")
