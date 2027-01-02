import Cleap.Bridge.M161Last
import Cleap.Bridge.M232Inside

/-!
# Step M232: what the command's second search shares with its first one

`PROTOCOL.md` has the rules, `run.py` writes the questions.
-/

namespace M232Ask

open Cleap.Bridge Cleap.Bridge.LeastPoint Cleap.Bridge.M232Inside
open Cleap.Bridge.M92Joint (Result Limits Kept Inner)
open Cleap.Bridge.M83Sums (Engine)
open Cleap.Bridge.M175Order (Order)
open Cleap.Bridge.M175Round (arrive)
open Cleap.Bridge.M63Joined (walk)
open Cleap.Bridge.M221Resume (start₁ start₂ test₁ test₂)

abbrev lim : Limits := NegFind.commandLimits
abbrev small : Limits := M182Retry.small lim

def says : NegFind.Found → String
  | .no _ => "no"
  | .yes y => s!"yes {y}"
  | .stopped _ => "stopped"

/-- Everything of a result that two runs could differ in, but for the text of the evidence. -/
def ends {n : Nat} {gs : List Con} (r : Result n gs Unit Unit) : List Nat :=
  let a := r.first.ending
  [a.rounds, a.pivots, a.divisors, a.last.held.st.facts.length, a.last.held.st.lines.length, a.last.held.refused] ++
    match r.second with
    | none => []
    | some b => let b := b.ending; [b.rounds, b.pivots, b.divisors, b.last.held.st.facts.length, b.last.held.st.lines.length, b.last.held.refused, b.last.held.st.peak]

/-- The evidence, line by line. -/
def lines {n : Nat} {gs : List Con} (r : Result n gs Unit Unit) : List M23Round.Line :=
  r.first.ending.last.held.st.lines ++ ((r.second.map (·.ending.last.held.st.lines)).getD [])

def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let a ← IO.monoNanosNow
  let x ← IO.lazyPure f
  return (x, ((← IO.monoNanosNow) - a) / 1000)

/-! ## Round by round -/

/-- One round: the facts that it begins with, the microseconds up to its divisions and for them, and how many divisions it made. -/
structure Round where
  facts : List (M23Round.Src × M23Round.Row)
  before : Nat
  dividing : Nat
  divisions : Nat

/-- The rounds of a half, in parts, and how it ends. -/
def rounds {σ : Type} (E : Engine σ) (n : Nat) (gs : List Con) (c : Inner) (ord : Order) : (k fuel allow : Nat) → Kept σ Unit Unit → Array Round → IO (Array Round × Nat × Nat)
  | 0, fuel, allow, _, got => return (got, fuel, allow)
  | k + 1, fuel, allow, a, got => do
    let facts := E.facts a.held.st
    match ← timed fun _ => arrive E n gs c .none k fuel allow none a with
    | (.error e, t) => return (got.push ⟨facts, t, 0, 0⟩, e.pivots, allow)
    | (.ok (left, b), t) =>
      let (x, t') ← timed fun _ => walk (fun a => E.idle a.held.st) (Kept.cut E n gs c .none) (ord facts) allow b
      let got := got.push ⟨facts, t, t', allow - x.2.1⟩
      if E.same x.1.held.st a.held.st then return (got, left, x.2.1) else rounds E n gs c ord k left x.2.1 x.1 got

/-- Both halves of a search. -/
def halves (ord : Order) (l : Limits) (n : Nat) (gs : List Con) : IO (Array Round × Array Round) := do
  let (x, p, d) ← rounds (M83Sums.firstHalf n gs l.facts l.early) n gs l.caps.inner ord l.rounds l.pivots l.divisors (start₁ gs) #[]
  let (y, _, _) ← rounds (M83Sums.secondHalf n gs l.toLimits l.early) n gs l.caps.inner ord l.rounds p (l.second.getD d) (start₂ gs) #[]
  return (x, y)

/-- For the later rounds of a half of the second search: how many there are, how many begin with facts that a round of the first search began with, with the same rows in the same order, and with the same rows in any order. Then the microseconds for the comparison of the facts, and for the work up to the divisions. -/
def later (one two : Array Round) : IO (List Nat) := do
  let two := two.toList.drop 1
  let (hits, t) ← timed fun _ => (two.filter fun r => one.any fun s => decide (s.facts = r.facts)).length
  let rows := (two.filter fun r => one.any fun s => s.facts.map (·.2) == r.facts.map (·.2)).length
  let any := (two.filter fun r => one.any fun s => (s.facts.map (·.2)).isPerm (r.facts.map (·.2))).length
  return [two.length, hits, rows, any, t, (two.map (·.before)).sum, (two.map (·.dividing)).sum]

/-- How many divisions a mark has, and whether the second search begins with them. -/
def shared {σ : Type} (ord : Order) (gs : List Con) (m : Option (Mark σ)) (pass : Mark σ → Bool) : String := match m with
  | none => "none"
  | some m => if !pass m then "start" else if (follow m.tried m.place (first (ord (M46Allow.initial gs).facts))).isSome then s!"{m.tried}" else s!"other {m.tried}"

/-- One line: the question, the second search's answer, whether everything is the same from the marks, where its halves begin, and the rounds. -/
def ask (i n : Nat) (gs : List Con) : IO Unit := do
  let (r, ms) := findMarked n (gs.map M174Divide.tight) id lim small
  unless M161Last.says (M144Stops.foundOf r) = none && M182Retry.missed r.barriers do
    IO.println s!"ASK\t{i}\tno second search"
    return
  unless gs.all fun c => M20Linear.gcds c.cs ≤ 1 do
    IO.println s!"ASK\t{i}\tcommon"
    return
  let second := M175Order.runBy M182Retry.order n gs small
  let other := findFrom n gs M182Retry.order lim small ms
  let found := says (M144Stops.foundOf second)
  let same := found == says (M144Stops.foundOf other) && ends second == ends other && second.barriers == other.barriers && lines second == lines other
  let at₁ := shared M182Retry.order gs ms.first fun m => m.used ≤ small.pivots && test₁ lim small m.state && m.tried ≤ small.divisors && test₁ lim small m.inner
  let at₂ := if other.second.isNone then "none" else shared M182Retry.order gs ms.later fun m => m.used ≤ other.first.ending.pivots && test₂ lim small m.state && m.tried ≤ other.first.ending.divisors && test₂ lim small m.inner
  let (x, y) ← halves id lim n gs
  let (x', y') ← halves M182Retry.order small n gs
  let y' := if other.second.isNone then #[] else y'
  let sums ← later x x'
  let sums' ← later y y'
  let begins (r : Array Round) := (r[0]?.map fun r => [r.before, r.dividing, r.divisions]).getD [0, 0, 0]
  let text (l : List Nat) := " ".intercalate (l.map toString)
  IO.println s!"ASK\t{i}\tasked\t{found}\t{same}\t{at₁}\t{at₂}\t{text (begins x' ++ sums)}\t{text (begins y' ++ sums')}"

/-! ## The later rounds that begin with the same facts (added after the count) -/

/-- The states that the rounds of a half begin with, the states before their divisions, and the steps that they had and needed. -/
def states {σ : Type} (E : Engine σ) (n : Nat) (gs : List Con) (c : Inner) (ord : Order) : (k fuel allow : Nat) → Kept σ Unit Unit → List (Kept σ Unit Unit × Option (Kept σ Unit Unit) × Nat × Nat)
  | 0, _, _, _ => []
  | k + 1, fuel, allow, a => match arrive E n gs c .none k fuel allow none a with
    | .error e => [(a, none, fuel, fuel - e.pivots)]
    | .ok (left, b) =>
      let x := walk (fun a => E.idle a.held.st) (Kept.cut E n gs c .none) (ord (E.facts a.held.st)) allow b
      (a, some b, fuel, fuel - left) :: if E.same x.1.held.st a.held.st then [] else states E n gs c ord k left x.2.1 x.1

/-- For each later round of a half of the second search: its number, its steps, and for the round of the first search with the same facts whether the archive is the same, and whether the rule `arrive_again` holds. -/
def again {σ : Type} (E E' : Engine σ) (pass : Kept σ Unit Unit → Bool) (one two : List (Kept σ Unit Unit × Option (Kept σ Unit Unit) × Nat × Nat)) : List (Nat × Nat × Option (Bool × Bool)) :=
  (two.zipIdx.drop 1).map fun ((a, _, fuel, used), i) => (i, used, (one.find? fun (x, _) => decide (E.facts x.held.st = E'.facts a.held.st)).map fun (x, b, _, needed) =>
    let same := decide (E.lines x.held.st = E'.lines a.held.st)
    (same, same && needed ≤ fuel && a.held.refused == 0 && (b.map pass).getD false))

def later₂ (i n : Nat) (gs : List Con) : IO Unit := do
  let r := M175Order.runBy id n gs lim
  let r' := M175Order.runBy M182Retry.order n gs small
  let E (l : Limits) := M83Sums.firstHalf n gs l.facts l.early
  let F (l : Limits) := M83Sums.secondHalf n gs l.toLimits l.early
  let x (l : Limits) (ord : Order) := states (E l) n gs l.caps.inner ord l.rounds l.pivots l.divisors (start₁ gs)
  let y (l : Limits) (ord : Order) (r : Result n gs Unit Unit) := states (F l) n gs l.caps.inner ord l.rounds r.first.ending.pivots (l.second.getD r.first.ending.divisors) (start₂ gs)
  IO.println s!"AGAIN\t{i}\t{again (E lim) (E small) (test₁ lim small) (x lim id) (x small M182Retry.order)}\t{again (F lim) (F small) (test₂ lim small) (y lim id r) (y small M182Retry.order r')}\t{ends r}\t{ends r'}"

@[noinline] def both (n : Nat) (gs : List Con) : Unit → String := fun _ => says (M182Retry.look n gs lim ()).1
@[noinline] def joined (n : Nat) (gs : List Con) : Unit → String := fun _ => says (look n gs lim).1
@[noinline] def plain (n : Nat) (gs : List Con) : Unit → Result n gs Unit Unit := fun _ => M175Order.runBy id n gs lim
@[noinline] def firstMarked (n : Nat) (gs : List Con) : Unit → Result n gs Unit Unit × Marks := fun _ => findMarked n gs id lim small
@[noinline] def second (n : Nat) (gs : List Con) : Unit → String := fun _ => says (M182Retry.again n gs lim)
@[noinline] def resumed (n : Nat) (gs : List Con) (ms : M221Resume.Marks) : Unit → String := fun _ => says (M144Stops.foundOf (M221Resume.findFrom n gs M182Retry.order lim small ms))
@[noinline] def inside (n : Nat) (gs : List Con) (ms : Marks) : Unit → String := fun _ => says (M144Stops.foundOf (findFrom n gs M182Retry.order lim small ms))

/-- Microseconds, a list for each way, in `count` rounds. Every other round goes backwards. -/
def time (i count n : Nat) (gs : List Con) : IO Unit := do
  let (_, old) := M221Resume.findMarked n gs id lim
  let (_, ms) := firstMarked n gs ()
  let t {α : Type} (f : Unit → α) : IO Nat := return (← timed f).2
  let ways : List (String × IO Nat) := [("both", t (both n gs)), ("joined", t (joined n gs)), ("plain", t (plain n gs)), ("marked", t (firstMarked n gs)),
    ("second", t (second n gs)), ("resumed", t (resumed n gs old)), ("inside", t (inside n gs ms))]
  let mut got : List (String × Nat) := []
  for k in [0:count] do
    for (w, x) in if k % 2 = 0 then ways else ways.reverse do
      got := got ++ [(w, ← x)]
  IO.println s!"TIME\t{i}\t{"\t".intercalate (ways.map fun (w, _) => s!"{w} {" ".intercalate ((got.filter (·.1 == w)).map fun x => toString x.2)}")}"

end M232Ask
