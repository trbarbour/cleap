import Cleap.Bridge.M161Last
import Cleap.Bridge.M221Resume

/-!
# Cleap.Tests.M221Tests: a second search from the first one's marks (step M221)

doc/reports/REPORT-M221.md.

* `no_rule`: **what the command keeps of the first search isn't enough** to leave out the second one, proved by the kernel with two questions.
* `fewer_finds`, `refuted` and the six held-out answers of step M210: the second search from the marks finds them.
* `leaves_out`: a second search that may be left out, and the proof.
* Controls: too few places for facts, a broken test, a refused sum, a common divisor.
-/

namespace Cleap.Tests.M221Tests

open Cleap.Bridge Cleap.Bridge.LeastPoint Cleap.Bridge.M221Resume

/-- `cs · y = t`. -/
def equal (cs : List Int) (t : Int) : List Con := [⟨1, cs, -t⟩, ⟨2, cs.map (- ·), t⟩]

abbrev lim : M92Joint.Limits := NegFind.commandLimits
abbrev small : M92Joint.Limits := M182Retry.small lim

/-- Which marks pass their tests. -/
def passes (ms : Marks) (lim lim' : M92Joint.Limits) : Option Bool × Option Bool := (ms.first.map fun m => m.used ≤ lim'.pivots && test₁ lim lim' m.state, ms.later.map fun m => test₂ lim lim' m.state)

/-! ## The reply and its barriers aren't enough -/

/-- Step M210's small limits: two rounds, five facts and `d` divisions. -/
def few (d : Nat) : M92Joint.Limits := { lim with rounds := 2, facts := 5, divisors := d }

/-- What the command keeps of a first search with six divisions for `7x + 10y + 16z = t`: whether it has an answer, and what stopped it. -/
def trace (t : Int) : Option Bool × List M135Miss.Barrier :=
  let r := M92Joint.run 3 (equal [7, 10, 16] t) (few 6)
  (M161Last.says (M144Stops.foundOf r), r.barriers)

/-- The second search, with five. -/
def second (t : Int) : Option Bool := M161Last.says (M144Stops.foundOf (M92Joint.run 3 (equal [7, 10, 16] t) (few 5)))

set_option maxRecDepth 100000 in
/-- **116 and 15 leave the same trace**, and the second search has an answer for 116 alone. -/
theorem same_trace : trace 116 = trace 15 ∧ (trace 116).1 = none ∧ M182Retry.missed (trace 116).2 = true ∧ second 116 = some true ∧ second 15 = none := by decide +kernel

/-- **So no rule on that trace is safe and of any use here.** One that loses no answer leaves out neither. -/
theorem no_rule (skip : Option Bool × List M135Miss.Barrier → Bool) (safe : ∀ t, skip (trace t) = true → second t = none) : skip (trace 116) = false ∧ skip (trace 15) = false := by
  have h : skip (trace 116) = false := by
    cases e : skip (trace 116) with
    | false => rfl
    | true => exact nomatch same_trace.2.2.2.1.symm.trans (safe _ e)
  exact ⟨h, same_trace.1 ▸ h⟩

/-- Two questions of step M189's `trap0` and `trap1`, which the command asks with its own limits. Even what stopped the first search is the same. -/
def trap (a b t c : Int) : List Con :=
  [⟨1, [0, 0, 0, 1], -5⟩, ⟨2, [0, 0, 0, 0], -2⟩, ⟨3, [a, b, 0, 0], t⟩, ⟨4, [c, -3 * c, 1, 0], -3⟩, ⟨5, [0, 0, -1, 0], 1⟩, ⟨6, [-c, 3 * c, 1, 0], 0⟩, ⟨7, [0, 0, 0, 1], -8⟩]

def trap0 : List Con := trap (-2514736117974) (-9675740641045) 74372677113966 13
def trap1 : List Con := trap (-588045034250) (-2516014436161) 43711740182247 3

#guard (M174Divide.look 4 trap0 lim ()).2 = (M174Divide.look 4 trap1 lim ()).2
#guard M161Last.says (M182Retry.again 4 trap0 lim) = some false
#guard M161Last.says (M182Retry.again 4 trap1 lim) = none

/-! ## From the marks -/

/-- The marks of a first search with the limits `l`, and the second search with `l'` from there. -/
def resumedFrom (n : Nat) (gs : List Con) (l l' : M92Joint.Limits) : (Option Bool × Option Bool) × Bool × Option Bool :=
  let ms := (findMarked n gs id l).2
  (passes ms l l', outOfSteps l l' ms, M161Last.says (M144Stops.foundOf (findFrom n gs M182Retry.order l l' ms)))

set_option maxRecDepth 100000 in
/-- **Step M210's `fewer_finds`**: the first search has six divisions and no answer. The second has five, begins at the first one's mark in the first half, and finds the solution. The second half had more than five facts already, so that half starts from the beginning. It isn't left out. -/
theorem fewer_finds : trace 116 = trace 15 ∧ resumedFrom 3 (equal [7, 10, 16] 116) (few 6) (few 5) = ((some true, some false), false, some true) := by decide +kernel

/-- Step M210's `refuted`, at the command's limits. -/
def refuted : List Con := equal [262, 1628, 1721, 1713, 1629, 1435] 21971

#guard resumedFrom 6 refuted lim small = ((some true, some true), false, some true)

/-- **The six held-out questions that step M210's rule would have lost.** -/
def heldOut : List (Nat × List Con) := [
  (5, [⟨1, [141, 460, 488, 697, -146], -2277⟩, ⟨2, [-141, -460, -488, -697, 146], 2270⟩, ⟨3, [0, 3, 0, 2, 0], -58⟩]),
  (4, [⟨1, [52, 560, 283, 620], -2057⟩, ⟨2, [-52, -560, -283, -620], 2050⟩, ⟨3, [0, 2, 0, 3], -17⟩]),
  (5, equal [59, 290, 819, 456, 890] 1455),
  (6, [⟨1, [117, 61, -297, 264, 43, 39], -2135⟩, ⟨2, [295, 187, -154, -292, -292, -287], 2979⟩, ⟨3, [-163, 65, 37, 11, 163, 146], -1637⟩, ⟨4, [-286, 166, 35, 241, 257, 230], -3904⟩]),
  (4, [⟨1, [525, 918, 589, -298], -2260⟩, ⟨2, [-525, -918, -589, 298], 2252⟩, ⟨3, [0, 2, 1, 1], -54⟩]),
  (6, equal [922, 541, 130, 574, 270, 647] 2728)]

#guard heldOut.all fun (n, gs) => resumedFrom n gs lim small = ((some true, some true), false, some true)

/-- The same answers, the same points, by the two searches together. -/
def pointOf : NegFind.Found → Option (List Nat)
  | .yes y => some y
  | _ => none

#guard heldOut.map (fun (n, gs) => pointOf (look n gs lim).1) = [some [3, 1, 0, 2, 0], some [34, 0, 1, 0], some [5, 4, 0, 0, 0], some [0, 2, 3, 11, 0, 0], some [6, 0, 0, 3], some [0, 0, 8, 2, 2, 0]]

/-! ## Left out -/

/-- The second search's small limits with `p` steps. -/
def steps (p : Nat) : M92Joint.Limits := { few 5 with pivots := p }

set_option maxRecDepth 100000 in
/-- For 15 the first search makes four steps before the first divisions of its first half. Three aren't enough, and four are. -/
theorem needs_four : outOfSteps (few 6) (steps 3) (findMarked 3 (equal [7, 10, 16] 15) id (few 6)).2 = true ∧
    outOfSteps (few 6) (steps 4) (findMarked 3 (equal [7, 10, 16] 15) id (few 6)).2 = false := by decide +kernel

/-- **A second search that may be left out**, whatever the order of its divisions. It isn't run. -/
theorem leaves_out (ord : M175Order.Order) : M144Stops.foundOf (M175Order.runBy ord 3 (equal [7, 10, 16] 15) (steps 3)) = .stopped .limit := outOfSteps_none needs_four.1

/-! ## Controls -/

/-- **Three places for facts**: the marks don't pass, and both halves start from the beginning. -/
def threeFacts : M92Joint.Limits := { few 5 with facts := 3 }

#guard resumedFrom 3 (equal [7, 10, 16] 116) (few 6) threeFacts = ((some false, some false), false, none)

/-- **A broken test**: one that lets every mark through. The half then ends with more facts than it may have. -/
def facts (test : M92Joint.Kept M30Bound.State Unit Unit → Bool) : Nat :=
  let gs := equal [7, 10, 16] 116
  (resumed 3 gs (M83Sums.firstHalf 3 gs 3 lim.early) lim.caps.inner id test 2 2000 5 (start₁ gs) (findMarked 3 gs id (few 6)).2.first).last.held.st.facts.length

#guard facts (test₁ (few 6) threeFacts) = 3
#guard facts (fun _ => true) = 5

/-- **Sums of 8 bits in the first search**: one is refused on the way, so the longer sums may make a difference. -/
def shortSums : M92Joint.Limits := { lim with caps := { lim.caps with rounds := 8 } }

#guard resumedFrom 6 refuted shortSums small = ((some false, some false), false, some true)

/-- **A guard with a common divisor** is another guard for the first search. Then the second one starts from the beginning. -/
def common : List Con := [⟨1, [2000, 4000], -6001⟩, ⟨2, [-2000, -4000], 6001⟩]

example : (common.all fun c => M20Linear.gcds c.cs ≤ 1) = false := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M221Resume.look_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms look_same
/-- info: 'Cleap.Bridge.M221Resume.findFrom_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms findFrom_same
/-- info: 'Cleap.Bridge.M221Resume.outOfSteps_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms outOfSteps_none
/-- info: 'Cleap.Tests.M221Tests.no_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_rule
/-- info: 'Cleap.Tests.M221Tests.fewer_finds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fewer_finds
/-- info: 'Cleap.Tests.M221Tests.leaves_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms leaves_out

end Cleap.Tests.M221Tests
