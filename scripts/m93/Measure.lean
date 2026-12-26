import Cleap.Bridge.M21Client
import Cleap.Bridge.M34Split
import Cleap.Bridge.M93Reuse

/-!
# The measurement of step M93 (doc/TASK-LEAN-AFTER-811.md, M93)

`m93 FILE LIMITS WAY` runs a finder on each request of FILE, on the rows that Lean builds from the original term, with the allowances of step M83's measurement. LIMITS is
`BITS+FINAL`, for the sums of the rounds and for the last one. WAY is

* `m83`, step M83's finder, or `stop`, the same without its second half where the last sum of the first one was refused. **`stop` is a broken control**.
* `plain`, `refusals` or `sums`: this step's finder with a store that keeps nothing, refused sums, or all. `+leave` behind it: without a second half that would repeat the
  first round.

A line of the output: the name, the value, the reply, rounds, simplex steps, facts, divisors (as far as they were run), microseconds, and the evidence as in step M83.

`m93 FILE LIMITS WAY count`: the name, the value, 1 if the second half was left out and 0 if not, how often the store was asked, how often it knew the bits and how often the sum.

`m93 FILE LIMITS repeats`: one line for each request whose first half ended at a refused last sum: the name, the value, the round of that sum in each half (0 if the second one had
none), whether it was the same sum (`same`, `reordered`, `other`, or `none`), the bits of the first one, and how the second half ended.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round
open Cleap.Bridge

namespace M93Measure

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

def showReply {n : Nat} {gs : List Con} : M51Retire.Found n gs → String × String
  | .replied (.excluded D _) => ("excluded", showDerivation D)
  | .replied (.point y ..) => ("point", toString y)
  | .replied (.stopped w) => ("stopped", showFinder w)
  | .archive => ("stopped", "archive")

def show63 {n : Nat} {gs : List Con} : M63Joined.Found n gs → String × String
  | .whole f => showReply f
  | .short l w => ("stopped", s!"{match l.cause with | .exhausted => "exhausted" | .skipped => "skipped"} {w.elim "archive" showFinder}")

def showWide : Option M83Sums.Wide → String
  | none => "-/"
  | some w => (match w.place with
    | .bound j => s!"bound{j}"
    | .sum d => s!"sum{d.length}"
    | .cut d => s!"cut{d}"
    | .final => "final"
    | .replay => "replay") ++ s!"/{w.bits}"

def showHalt : M83Sums.Halt → String
  | .stop w => showFinder w
  | .archive => "archive"
  | .final b => s!"final {b}/"
  | .replay b => s!"replay {b}/"

def show83 {n : Nat} {gs : List Con} : M83Sums.Found n gs → String × String
  | .told f => show63 f
  | .wide a b _ why => ("stopped", s!"wide {showWide a} {showWide b} {showHalt why}")

def base : M63Joined.Limits := { divisors := 500, second := some 500 }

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

/-- What was run: rounds, simplex steps, facts and divisors of both halves. -/
def work {n : Nat} {gs : List Con} (a : M83Sums.Part n gs M30Bound.State) (b : Option (M83Sums.Part n gs M51Retire.State)) : List Nat :=
  let a := a.ending
  match b with
  | none => [base.rounds - a.rounds, base.pivots - a.pivots, a.enter.st.facts.length, base.divisors - a.divisors]
  | some b => [(base.rounds - a.rounds) + (base.rounds - b.ending.rounds), base.pivots - b.ending.pivots, b.ending.last.st.facts.length,
      (base.divisors - a.divisors) + (500 - b.ending.divisors)]

/-! ## The ways -/

inductive Way where
  | m83
  | stop
  | reuse (w : M93Reuse.Way)

def readWay : String → Except String Way
  | "m83" => .ok .m83
  | "stop" => .ok .stop
  | s => do
    let (s, leave) := match s.splitOn "+" with | [s, "leave"] => (s, true) | _ => (s, false)
    let keep ← match s with
      | "plain" => .ok .nothing
      | "refusals" => .ok .refusals
      | "sums" => .ok .sums
      | _ => .error s!"not a way: {s}"
    return .reuse { keep, leave }

def readLimits (s : String) : Except String M83Sums.Limits := do
  let [a, b] := s.splitOn "+" | throw s
  return ⟨base, some (← number a), some (← number b)⟩

/-- Step M83's finder, without a second half after any refused last sum. Its reply can be another one. -/
def stopped {n : Nat} {gs : List Con} (lim : M83Sums.Limits) : M83Sums.Found n gs × M83Sums.Part n gs M30Bound.State × Option (M83Sums.Part n gs M51Retire.State) :=
  let a := M83Sums.firstPart n gs lim
  match a.told with
  | .wide (.final _) => (M83Sums.conclude a.ending.last.wide none a.ending.left a.told, a, none)
  | _ => if a.told.answers then (M83Sums.conclude a.ending.last.wide none a.ending.left a.told, a, none) else
    let b := M83Sums.laterPart n gs lim a
    (M83Sums.conclude a.ending.last.wide b.ending.last.wide b.ending.left b.told, a, some b)

def run (lim : M83Sums.Limits) (way : Way) (r : Request) : IO Unit := do
  let (n, gs) ← rowsOf r
  let ((found, a, b), t) ← match way with
    | .m83 => timed fun _ => let x := M83Sums.find n gs lim; (x.found, x.first, x.second)
    | .stop => timed fun _ => stopped lim
    | .reuse w => timed fun _ => let x := M93Reuse.find n gs w lim; (x.found, x.first, x.second)
  let (word, text) := show83 found
  IO.println ("\t".intercalate ([r.name, (r.value.map toString).getD "any", word] ++ (work a b).map toString ++ [toString t, text]))

def count (lim : M83Sums.Limits) (w : M93Reuse.Way) (r : Request) : IO Unit := do
  let (n, gs) ← rowsOf r
  let x := M93Reuse.find n gs w lim
  let left := !x.first.told.answers && x.second.isNone
  IO.println ("\t".intercalate ([r.name, (r.value.map toString).getD "any"] ++ [if left then 1 else 0, x.hits.asked, x.hits.bits, x.hits.rows].map toString))

/-! ## The last sums of both halves -/

/-- The last sum by its rows, with the names of `0 ≤ y` as rows, too. -/
def lastSum {σ : Type} {n : Nat} {gs : List Con} (E : M83Sums.Engine σ) (e : M83Sums.End n gs (M83Sums.Held σ)) : Option M93Store.Key :=
  match e.met with
  | .clash ps => M93Store.keyOf n gs (E.lines e.enter.st) ps
  | _ => none

def repeated (lim : M83Sums.Limits) (r : Request) : IO Unit := do
  let (n, gs) ← rowsOf r
  let x := M83Sums.find n gs lim
  let (.wide (.final bits), some b) := (x.first.told, x.second) | return
  let k := lastSum (M83Sums.firstHalf n gs lim.facts lim.early) x.first.ending
  let k' := lastSum (M83Sums.secondHalf n gs lim.joined.toLimits lim.early) b.ending
  let sorted := fun (k : Option M93Store.Key) => k.map fun k => (k.map reprStr).mergeSort
  let which := if k'.isNone then "none" else if k = k' then "same" else if sorted k = sorted k' then "reordered" else "other"
  let round := fun (left : Nat) => lim.rounds - left + 1
  let ended := match b.told with
    | .wide w => showHalt w
    | .said f => match showReply f with | ("stopped", w) => w | (w, _) => w
  IO.println ("\t".intercalate [r.name, (r.value.map toString).getD "any", toString (round x.first.ending.rounds),
    toString (if k'.isNone then 0 else round b.ending.rounds), which, toString bits, ended])

end M93Measure

open M93Measure in
def main (args : List String) : IO Unit := do
  match args with
  | [file, limits, "repeats"] => let lim ← IO.ofExcept (readLimits limits); for r in ← requests file do repeated lim r
  | [file, limits, way] => let lim ← IO.ofExcept (readLimits limits); let way ← IO.ofExcept (readWay way); for r in ← requests file do run lim way r
  | [file, limits, way, "count"] =>
    let lim ← IO.ofExcept (readLimits limits)
    let .reuse w ← IO.ofExcept (readWay way) | throw (.userError "only a way with a store has counts")
    for r in ← requests file do count lim w r
  | _ => throw (.userError "m93 FILE BITS+FINAL WAY [count], or m93 FILE BITS+FINAL repeats")
