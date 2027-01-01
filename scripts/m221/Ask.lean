import Cleap.Bridge.M161Last
import Cleap.Bridge.M221Resume

/-!
# Step M221: the second search from the first one's marks, for recorded and drawn questions

`PROTOCOL.md` has the rules, `run.py` writes the questions.
-/

namespace M221Ask

open Cleap.Bridge Cleap.Bridge.LeastPoint Cleap.Bridge.M221Resume
open Cleap.Bridge.M92Joint (Result Limits)

abbrev lim : Limits := NegFind.commandLimits
abbrev small : Limits := M182Retry.small lim

def says : NegFind.Found → String
  | .no _ => "no"
  | .yes y => s!"yes {y}"
  | .stopped _ => "stopped"

/-- Everything of a result that two runs could differ in, but for the text of the evidence: answers, steps, divisions, rounds, facts and lines of both halves, refused sums. -/
def ends {n : Nat} {gs : List Con} (r : Result n gs Unit Unit) : List Nat :=
  let a := r.first.ending
  [a.rounds, a.pivots, a.divisors, a.last.held.st.facts.length, a.last.held.st.lines.length, a.last.held.refused] ++
    match r.second with
    | none => []
    | some b => let b := b.ending; [b.rounds, b.pivots, b.divisors, b.last.held.st.facts.length, b.last.held.st.lines.length, b.last.held.refused, b.last.held.st.peak]

def stepsOf {n : Nat} {gs : List Con} (l : Limits) (r : Result n gs Unit Unit) : Nat :=
  l.pivots - (r.second.map (·.ending.pivots)).getD r.first.ending.pivots

/-- One line: the question, whether its guards have no common divisor, the marks' steps, whether they pass, whether the search may be left out, both answers, whether everything is the same, the second search's steps, and the evidence's length. -/
def ask (i n : Nat) (gs : List Con) : IO Unit := do
  let plain := gs.all fun c => M20Linear.gcds c.cs ≤ 1
  let (r, ms) := findMarked n (gs.map M174Divide.tight) id lim
  unless M161Last.says (M144Stops.foundOf r) = none && M182Retry.missed r.barriers do
    IO.println s!"ASK\t{i}\tno second search"
    return
  let second := M175Order.runBy M182Retry.order n gs small
  let found := M144Stops.foundOf second
  unless plain do
    IO.println s!"ASK\t{i}\tcommon\t{says found}\t{stepsOf small second}"
    return
  let other := findFrom n gs M182Retry.order lim small ms
  let pass₁ := (ms.first.map fun m => m.used ≤ small.pivots && test₁ lim small m.state).getD false
  -- The second half doesn't run if the first one answers.
  let pass₂ := other.second.isSome && (ms.later.map fun m => m.used ≤ other.first.ending.pivots && test₂ lim small m.state).getD false
  let same := says found == says (M144Stops.foundOf other) && ends second == ends other && second.barriers == other.barriers
  IO.println s!"ASK\t{i}\tasked\t{says found}\t{stepsOf small second}\t{(ms.first.map (·.used)).getD 0}\t{(ms.later.map (·.used)).getD 0}\t{pass₁}\t{pass₂}\t{outOfSteps lim small ms}\t{same}"

@[noinline] def both (n : Nat) (gs : List Con) : Unit → String := fun _ => says (M182Retry.look n gs lim ()).1
@[noinline] def joined (n : Nat) (gs : List Con) : Unit → String := fun _ => says (look n gs lim).1
@[noinline] def first (n : Nat) (gs : List Con) : Unit → String := fun _ => says (M174Divide.look n gs lim ()).1
@[noinline] def firstMarked (n : Nat) (gs : List Con) : Unit → Result n gs Unit Unit × Marks := fun _ => findMarked n gs id lim
@[noinline] def second (n : Nat) (gs : List Con) : Unit → String := fun _ => says (M182Retry.again n gs lim)
@[noinline] def resumed (n : Nat) (gs : List Con) (ms : Marks) : Unit → String := fun _ => says (M144Stops.foundOf (findFrom n gs M182Retry.order lim small ms))

def timed {α : Type} (f : Unit → α) : IO Nat := do
  let a ← IO.monoNanosNow
  let _ ← IO.lazyPure f
  return ((← IO.monoNanosNow) - a) / 1000

/-- Microseconds, a list for each way, in `rounds` rounds. Every other round goes backwards. -/
def time (i rounds n : Nat) (gs : List Con) : IO Unit := do
  let (_, ms) := firstMarked n gs ()
  let ways : List (String × IO Nat) := [("both", timed (both n gs)), ("joined", timed (joined n gs)), ("first", timed (first n gs)), ("marked", timed (firstMarked n gs)),
    ("second", timed (second n gs)), ("resumed", timed (resumed n gs ms))]
  let mut got : List (String × Nat) := []
  for k in [0:rounds] do
    for (w, x) in if k % 2 = 0 then ways else ways.reverse do
      got := got ++ [(w, ← x)]
  IO.println s!"TIME\t{i}\t{"\t".intercalate (ways.map fun (w, _) => s!"{w} {" ".intercalate ((got.filter (·.1 == w)).map fun x => toString x.2)}")}"

end M221Ask
