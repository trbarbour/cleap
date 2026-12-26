import Cleap.Bridge.M21Client
import Cleap.Bridge.M34Split
import Cleap.Bridge.M92Stages

/-!
# The measurement of step M92 (doc/TASK-LEAN-AFTER-811.md, M92)

`m92 FILE WAY` runs a finder on each request of FILE, on the rows that Lean builds from the original term, with step M83's limits for the work. WAY is `any/ROUNDS+FINAL`, step M83's finder with these limits, each a number
or `any`, or `TABLE/ROUNDS+FINAL`, this step's. A line of the output: the name, the value, the reply, rounds, simplex steps, facts, divisors, microseconds, and the evidence: a derivation in the text of step M23, a point,
or the reason of the stop. `wide` stands in front where a sum was refused, then the first refused sum of each half with its bits, and why there is no answer. `table` stands in front where a table was refused and there is
no answer, then the halt of each half, and the first refused sum of each.

`m92 FILE TABLE/ROUNDS+FINAL stages` runs this step's finder with notes, and stops if a number is over the bound of its stage or if the reply is another one. A line of the output: the name, the value, for each half (`-` if it
didn't run) the first refused sum, how the half ended, and the finished rounds, and then the most bits at each stage, the tables that rounds started with, the cuts, and those of them whose sum was longer than its fact.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round
open Cleap.Bridge

namespace M92Measure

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

def showStep : M92Joint.Halt → String
  | .start b => s!"start/{b}"
  | .objective b => s!"objective/{b}"
  | .step (.long b) => s!"step/{b}"
  | .step .zero => "zero/0"

/-- One line for a reply of either finder. -/
structure Said where
  word : String
  text : String
  /-- Rounds, simplex steps, facts and divisors of both halves. -/
  work : List Nat

def said83 {n : Nat} {gs : List Con} (r : M83Sums.Result n gs) : Said :=
  let a := r.first.ending
  let (word, text) := show83 r.found
  ⟨word, text, match r.second with
    | none => [base.rounds - a.rounds, base.pivots - a.pivots, a.enter.st.facts.length, base.divisors - a.divisors]
    | some b => [(base.rounds - a.rounds) + (base.rounds - b.ending.rounds), base.pivots - b.ending.pivots, b.ending.last.st.facts.length, (base.divisors - a.divisors) + (500 - b.ending.divisors)]⟩

def said92 {n : Nat} {gs : List Con} {ν μ : Type} (r : M92Joint.Result n gs ν μ) : Said :=
  let a := r.first.ending
  let wide2 := r.second.bind (·.ending.last.held.wide)
  let halt := fun (h : Option M92Joint.Halt) => h.elim "-/" showStep
  let (word, text) := match r.found with
    | .sums f => show83 f
    | .table x y => ("stopped", s!"table {halt x} {halt y} {showWide a.last.held.wide} {showWide wide2}")
  ⟨word, text, match r.second with
    | none => [base.rounds - a.rounds, base.pivots - a.pivots, a.enter.held.st.facts.length, base.divisors - a.divisors]
    | some b => [(base.rounds - a.rounds) + (base.rounds - b.ending.rounds), base.pivots - b.ending.pivots, b.ending.last.held.st.facts.length, (base.divisors - a.divisors) + (500 - b.ending.divisors)]⟩

/-- The limits of a way. Without one for the tables it is step M83's finder. -/
structure Way where
  table : Option Nat
  rounds : Option Nat
  final : Option Nat

def Way.joint (w : Way) : Except String M92Joint.Limits := match w.table, w.rounds, w.final with
  | some t, some r, some f => .ok { base with caps := { table := t, rounds := r, final := f } }
  | _, _, _ => .error "this step's finder needs all three limits"

def name (r : Request) : List String := [r.name, (r.value.map toString).getD "any"]

def run (w : Way) (r : Request) : IO Unit := do
  let (n, gs) ← rowsOf r
  let (s, t) ← match w.table with
    | none => do let (e, t) ← timed fun _ => M83Sums.find n gs ⟨base, w.rounds, w.final⟩; pure (said83 e, t)
    | some _ => do
      let lim ← IO.ofExcept w.joint
      let (e, t) ← timed fun _ => M92Joint.run n gs lim
      pure (said92 e, t)
  IO.println ("\t".intercalate (name r ++ [s.word] ++ s.work.map toString ++ [toString t, s.text]))

/-! ## Each stage -/

open M57Bits (len)
open M92Joint (Event Notes)
open M92Stages (Stage)

/-- The most bits at each stage, and the tables that rounds started with, the last one first. -/
structure Peak where
  starts : List Nat := []
  steps : Nat := 0
  most : List (Stage × Nat) := []
  cuts : Nat := 0
  /-- Cuts whose sum was longer than the fact. -/
  lent : Nat := 0

def bump (st : Stage) (b : Nat) : List (Stage × Nat) → List (Stage × Nat)
  | [] => [(st, b)]
  | (x, a) :: rest => if x = st then (x, max a b) :: rest else (x, a) :: bump st b rest

/-- The numbers are those of the theorems: `M76Loop.Event.numbers` and `M92Joint.Event.numbers`. -/
def watch (n : Nat) (gs : List Con) : Notes Peak Peak where
  start t p := { p with starts := M57Bits.Tab.size t :: p.starts }
  op o p := { p with steps := (M76Loop.Event.op o).numbers.foldl (fun m z => max m (len z)) p.steps }
  event e p :=
    let p := { p with most := (e.numbers n gs).foldl (fun m (s, z) => bump s (len z) m) p.most }
    match e with
    | .sum (.cut d) lines ((_, s) :: _) _ => match M23Round.find n gs lines lines.length s with
      | .ok r => { p with cuts := p.cuts + 1, lent := p.lent + if M77Width.width r < M77Width.width (M77Cut.summed d r) then 1 else 0 }
      | .error _ => p
    | _ => p

def closing (n : Nat) (gs : List Con) (c : M83Sums.Closed n gs) : String := match c with
  | .wide (.final b) => s!"final/{b}"
  | .wide (.replay b) => s!"replay/{b}"
  | .wide _ => "other/0"
  | .said f => (showReply f).1

/-- The most bits in the last sum, if it was made. -/
def lastBits {n : Nat} {gs : List Con} {σ ν μ : Type} (E : M83Sums.Engine σ) (c : M92Joint.Caps) (e : M92Joint.End n gs σ ν μ) : Nat := match e.way with
  | .met (.clash ps) =>
    let lines := E.lines e.enter.held.st
    if M66Find.needSum n gs lines ps ≤ c.final then (M66Width.formed n (M23Round.find n gs lines lines.length) ps).foldl (fun m z => max m (len z)) 0 else 0
  | _ => 0

/-- The most bits in the sums of a finished derivation. -/
def replayBits (n : Nat) (gs : List Con) (D : Derivation) : Nat :=
  D.lines.zipIdx.foldl (fun m (l, i) => match l.how with
    | .sum ps => (M66Width.formed n (M23Round.find n gs D.lines i) ps).foldl (fun m z => max m (len z)) m
    | .div .. => m) 0

def showHalf {n : Nat} {gs : List Con} {σ ν μ : Type} (p : M92Joint.Part n gs σ ν μ) : String :=
  let ending := match p.told with
    | .closed c => closing n gs c
    | .table h => showStep h
  ",".intercalate [showWide p.ending.last.held.wide, toString p.ending.last.held.refused, ending, toString (base.rounds - p.ending.rounds)]

def stages (w : Way) (r : Request) : IO Unit := do
  let (n, gs) ← rowsOf r
  let lim ← IO.ofExcept w.joint
  let e := M92Joint.find n gs lim (watch n gs) {} {}
  let plain := said92 (M92Joint.run n gs lim)
  unless plain.text = (said92 e).text ∧ plain.work = (said92 e).work do throw (.userError s!"{r.name}: another reply with notes")
  let tables := M92Stages.tablesOf e
  let events := M92Stages.eventsOf e
  let inner := lim.caps.inner
  for b in tables.steps :: tables.starts do
    unless b ≤ inner.table do throw (.userError s!"{r.name}: a table with {b} bits")
  for (s, b) in events.most do
    unless b ≤ inner.at n s do throw (.userError s!"{r.name}: {reprStr s} with {b} bits")
  let most := fun (s : Stage) => ((events.most.find? (·.1 = s)).map (·.2)).getD 0
  let last := max (lastBits (M83Sums.firstHalf n gs base.facts base.early) lim.caps e.first.ending)
    ((e.second.map fun b => lastBits (M83Sums.secondHalf n gs base.toLimits base.early) lim.caps b.ending).getD 0)
  let again := match e.found with
    | .sums (.told (.whole (.replied (.excluded D _)))) => replayBits n gs D
    | _ => 0
  let nums := [tables.steps, most .objective, most .terms, most .sum, most .single, most .point, last, again, events.cuts, events.lent]
  IO.println ("\t".intercalate (name r ++ [showHalf e.first, (e.second.map showHalf).getD "-", ",".intercalate (nums.map toString), ",".intercalate (tables.starts.reverse.map toString)]))

end M92Measure

def main (args : List String) : IO Unit := do
  let limit := fun (s : String) => if s == "any" then pure none else some <$> IO.ofExcept (M92Measure.number s)
  let way := fun (s : String) => do
    let [t, rest] := s.splitOn "/" | throw (.userError s!"not a way: {s}")
    let [a, b] := rest.splitOn "+" | throw (.userError s!"not a way: {s}")
    return (⟨← limit t, ← limit a, ← limit b⟩ : M92Measure.Way)
  match args with
  | [file, w] => let w ← way w; for r in ← M92Measure.requests file do M92Measure.run w r
  | [file, w, "stages"] => let w ← way w; for r in ← M92Measure.requests file do M92Measure.stages w r
  | _ => throw (.userError "m92 FILE TABLE/ROUNDS+FINAL [stages]")
