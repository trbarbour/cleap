import Cleap.Bridge.M21Client
import Cleap.Bridge.M34Split
import Cleap.Bridge.M83Sums

/-!
# The measurement of step M83 (doc/TASK-LEAN-AFTER-754.md, M83)

`m83 FILE WAY` runs a finder on each request of FILE, on the rows that Lean builds from the original term, with dominance, 60 facts, 500 divisors for each half, 8
rounds and 2,000 simplex steps. WAY is `m63`, step M63's finder, or `BITS+FINAL`, this step's with those limits, each a number or `any`. A line of the output: the
name, the value, the reply, rounds, simplex steps, facts, divisors, microseconds, and the evidence: a derivation in the text of step M23, a point, or the reason of
the stop. `wide` stands in front where a sum was refused, then the first refused sum of each half with its bits, and why there is no answer.

`m83 FILE WAY sums` runs the same search with a note of each sum that is made, and stops if the reply is another one. A line of the output: the name, the value, then
for each half (`-` if it didn't run) the sums made for bounds, for sums of unknowns and for cuts, the refused ones, the most bits estimated for a sum that was made, and the estimate for the last
sum. For the second half also the sums that the first one had made from the same rows. At the end the sums that the check makes again, or `-` without a derivation.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round
open Cleap.Bridge

namespace M83Measure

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

/-- The reply, then rounds, simplex steps, facts and divisors of both halves. -/
def work {n : Nat} {gs : List Con} (r : M83Sums.Result n gs) : List Nat :=
  let a := r.first.ending
  match r.second with
  | none => [base.rounds - a.rounds, base.pivots - a.pivots, a.enter.st.facts.length, base.divisors - a.divisors]
  | some b => [(base.rounds - a.rounds) + (base.rounds - b.ending.rounds), base.pivots - b.ending.pivots, b.ending.last.st.facts.length,
      (base.divisors - a.divisors) + (500 - b.ending.divisors)]

def run (way : Option (Option Nat × Option Nat)) (r : Request) : IO Unit := do
  let (n, gs) ← rowsOf r
  let ((word, text), w, t) ← match way with
    | none => do
      let ((found, w, _), t) ← timed fun _ => M63Joined.find n gs base
      pure (show63 found, [w.rounds, w.pivots, w.facts, w.divisors], t)
    | some (bits, final) => do
      let (e, t) ← timed fun _ => M83Sums.find n gs ⟨base, bits, final⟩
      pure (show83 e.found, work e, t)
  IO.println ("\t".intercalate ([r.name, (r.value.map toString).getD "any", word] ++ w.map toString ++ [toString t, text]))

/-! ## Each sum -/

open M83Sums (Engine Place)

/-- A sum by its rows, so that two halves with other numbers for their lines can be compared. -/
structure Made where
  kind : Nat
  terms : List (Int × Row)
  bits : Nat

/-- The same search with a note of each sum that is made. Step M23's `find` gives a row for each term, or `add` makes no sum. -/
def noted {σ : Type} (E : Engine σ) (n : Nat) (gs : List Con) : Engine (σ × Array Made) where
  lines s := E.lines s.1
  facts s := E.facts s.1
  add s p ps d :=
    let one := match ps with | [(1, _)] => true | _ => false
    let rows := ps.filterMap fun (m, s') => match M23Round.find n gs (E.lines s.1) (E.lines s.1).length s' with | .ok r => some (m, r) | .error _ => none
    let kind := match p with | .bound _ => 0 | .sum _ => 1 | _ => 2
    (E.add s.1 p ps d, if one then s.2 else s.2.push ⟨kind, rows, M83Sums.estimate n gs (E.lines s.1) p ps⟩)
  dirs := E.dirs
  idle s := E.idle s.1
  same a b := E.same a.1 b.1
  quiet s := E.quiet s.1

def showHalf {n : Nat} {gs : List Con} {σ : Type} (lines : List Line) (e : M83Sums.End n gs (M83Sums.Held (σ × Array Made))) (before : Array Made) : String :=
  let made := e.last.st.2
  let count := fun k => (made.filter (·.kind = k)).size
  let last := match e.met with | .clash ps => toString (M66Find.needSum n gs lines ps) | _ => "-"
  let known : Std.HashSet (List (Int × Row)) := before.foldl (fun s m => s.insert m.terms) {}
  ",".intercalate [toString (count 0), toString (count 1), toString (count 2), toString e.last.refused, toString (made.foldl (fun m x => max m x.bits) 0), last,
    toString (made.filter fun m => known.contains m.terms).size]

def sums (bits final : Option Nat) (r : Request) : IO Unit := do
  let (n, gs) ← rowsOf r
  let e := M83Sums.find n gs ⟨base, bits, final⟩
  let a := (M83Sums.gated (noted (M83Sums.firstHalf n gs base.facts base.early) n gs) n gs bits).rounds n gs base.rounds base.pivots base.divisors none
    { st := (M46Allow.initial gs, #[]) }
  let half := showHalf a.enter.st.1.lines a #[]
  let told := M83Sums.finish bits final a.enter.st.1.lines a.met
  let (second, found) := if told.answers then ("-", M83Sums.conclude a.last.wide none a.left told) else
    let b := (M83Sums.gated (noted (M83Sums.secondHalf n gs base.toLimits base.early) n gs) n gs bits).rounds n gs base.rounds a.pivots 500 none
      { st := (M51Retire.initial gs, #[]) }
    (showHalf b.enter.st.1.lines b a.last.st.2, M83Sums.conclude a.last.wide b.last.wide b.left (M83Sums.finish bits final b.enter.st.1.lines b.met))
  unless show83 found = show83 e.found do throw (.userError s!"{r.name}: {show83 found} and {show83 e.found}")
  let again := match found with
    | .told (.whole (.replied (.excluded D _))) => toString (D.lines.filter fun l => match l.how with | .sum _ => true | .div .. => false).length
    | _ => "-"
  IO.println ("\t".intercalate [r.name, (r.value.map toString).getD "any", half, second, again])

end M83Measure

def main (args : List String) : IO Unit := do
  let limit := fun (s : String) => if s == "any" then pure none else some <$> IO.ofExcept (M83Measure.number s)
  let limits := fun (way : String) => do
    let [a, b] := way.splitOn "+" | throw (.userError s!"not a way: {way}")
    return (← limit a, ← limit b)
  match args with
  | [file, "m63"] => for r in ← M83Measure.requests file do M83Measure.run none r
  | [file, way] => let way ← limits way; for r in ← M83Measure.requests file do M83Measure.run (some way) r
  | [file, way, "sums"] => let (a, b) ← limits way; for r in ← M83Measure.requests file do M83Measure.sums a b r
  | _ => throw (.userError "m83 FILE m63|BITS+FINAL, or m83 FILE BITS+FINAL sums")
