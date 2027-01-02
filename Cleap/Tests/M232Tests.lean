import Cleap.Bridge.M161Last
import Cleap.Bridge.M232Inside

/-!
# Cleap.Tests.M232Tests: a second search that begins among the first one's divisions (step M232)

doc/reports/REPORT-M232.md.

* `no_rule_both`: both values of step M221's control. The second search begins among the divisions for each, and only 116 has an answer.
* `refuted` and the six held-out answers of step M210: found from there.
* What the rule asks for, and what goes wrong without it: the order of the facts, their sources, the archive, the places for facts, the divisions and the steps that are left.
-/

namespace Cleap.Tests.M232Tests

open Cleap.Bridge Cleap.Bridge.LeastPoint Cleap.Bridge.M232Inside
open Cleap.Bridge.M23Round (Src)
open Cleap.Bridge.M92Joint (Limits Kept)
open Cleap.Bridge.M221Resume (start₁ start₂ test₁)

/-- `cs · y = t`. -/
def equal (cs : List Int) (t : Int) : List Con := [⟨1, cs, -t⟩, ⟨2, cs.map (- ·), t⟩]

abbrev lim : Limits := NegFind.commandLimits
abbrev small : Limits := M182Retry.small lim

/-- Step M210's small limits: two rounds, five facts and `d` divisions. -/
def few (d : Nat) : Limits := { lim with rounds := 2, facts := 5, divisors := d }

def says {n : Nat} {gs : List Con} (r : M92Joint.Result n gs Unit Unit) : Option Bool := M161Last.says (M144Stops.foundOf r)

/-- How many divisions a mark has, and how many of them the order `ord` begins with. -/
def shared {σ : Type} (ord : M175Order.Order) (gs : List Con) (m : Option (Mark σ)) : Option (Nat × Bool) :=
  m.map fun m => (m.tried, (follow m.tried m.place (first (ord (M46Allow.initial gs).facts))).isSome)

/-! ## Both values of the control -/

/-- The first search with six divisions for `7x + 10y + 16z = t` and the second one with five, from among the divisions of the first. -/
def control (t : Int) : Option (Nat × Bool) × Option Bool × Option Bool :=
  let gs := equal [7, 10, 16] t
  let (r, ms) := findMarked 3 gs id (few 6) (few 5)
  (shared id gs ms.first, says r, says (findFrom 3 gs id (few 6) (few 5) ms))

set_option maxRecDepth 100000 in
/-- **116 and 15**: the first search has no answer for either, and nothing that the command keeps of it tells them apart (`M221Tests.no_rule`). The second one begins with the first one's first division for both, because its five places are full by then, and finds the solution for 116. -/
theorem no_rule_both : control 116 = (some (0, true), none, some true) ∧ control 15 = (some (0, true), none, none) := by decide +kernel

/-- At the command's own limits `trap0` and `trap1` of step M189 are such a pair. -/
def trap (a b t c : Int) : List Con :=
  [⟨1, [0, 0, 0, 1], -5⟩, ⟨2, [0, 0, 0, 0], -2⟩, ⟨3, [a, b, 0, 0], t⟩, ⟨4, [c, -3 * c, 1, 0], -3⟩, ⟨5, [0, 0, -1, 0], 1⟩, ⟨6, [-c, 3 * c, 1, 0], 0⟩, ⟨7, [0, 0, 0, 1], -8⟩]

/-- For the second search other facts come first, so it begins where the divisions begin. -/
def trap0 : List Con := trap (-2514736117974) (-9675740641045) 74372677113966 13
def trap1 : List Con := trap (-588045034250) (-2516014436161) 43711740182247 3

/-- Step M210's `refuted`, and the six held-out questions that its rule would have lost, at the command's limits. -/
def found : List (Nat × List Con × List Nat) := [
  (5, [⟨1, [141, 460, 488, 697, -146], -2277⟩, ⟨2, [-141, -460, -488, -697, 146], 2270⟩, ⟨3, [0, 3, 0, 2, 0], -58⟩], [3, 1, 0, 2, 0]),
  (4, [⟨1, [52, 560, 283, 620], -2057⟩, ⟨2, [-52, -560, -283, -620], 2050⟩, ⟨3, [0, 2, 0, 3], -17⟩], [34, 0, 1, 0]),
  (5, equal [59, 290, 819, 456, 890] 1455, [5, 4, 0, 0, 0]),
  (6, [⟨1, [117, 61, -297, 264, 43, 39], -2135⟩, ⟨2, [295, 187, -154, -292, -292, -287], 2979⟩, ⟨3, [-163, 65, 37, 11, 163, 146], -1637⟩, ⟨4, [-286, 166, 35, 241, 257, 230], -3904⟩], [0, 2, 3, 11, 0, 0]),
  (4, [⟨1, [525, 918, 589, -298], -2260⟩, ⟨2, [-525, -918, -589, 298], 2252⟩, ⟨3, [0, 2, 1, 1], -54⟩], [6, 0, 0, 3]),
  (6, equal [922, 541, 130, 574, 270, 647] 2728, [0, 0, 8, 2, 2, 0])]

def refuted : List Con := equal [262, 1628, 1721, 1713, 1629, 1435] 21971

/-- Where the marks are for the second search of the command. -/
def begins (n : Nat) (gs : List Con) : Option (Nat × Bool) × Option (Nat × Bool) :=
  let ms := (findMarked n gs id lim small).2
  (shared M182Retry.order gs ms.first, shared M182Retry.order gs ms.later)

#guard begins 6 refuted = (some (32, true), some (17, true))
#guard M161Last.says (look 6 refuted lim).1 = some true

def pointOf : NegFind.Found → Option (List Nat)
  | .yes y => some y
  | _ => none

#guard (begins 4 trap0, M161Last.says (look 4 trap0 lim).1) = ((some (32, false), some (21, false)), some false)
#guard (begins 4 trap1, M161Last.says (look 4 trap1 lim).1) = ((some (32, false), some (21, false)), none)

/-! **They begin among the divisions of both halves, and have the same solutions.** -/

#guard found.map (fun (n, gs, _) => begins n gs) = [(some (35, true), some (27, true)), (some (33, true), some (28, true)), (some (33, true), some (23, true)), (some (36, true), some (28, true)), (some (34, true), some (24, true)), (some (32, true), some (16, true))]
#guard found.all fun (n, gs, y) => pointOf (look n gs lim).1 = some y

/-! ## What the rule asks for -/

/-- `7x + 10y + 16z = 116`. -/
def gs : List Con := equal [7, 10, 16] 116

/-- The first half with `m` places for facts. -/
abbrev half (m : Nat) := M83Sums.firstHalf 3 gs m .sound

/-- The first `k` divisions in an order, from the guards alone. -/
def cuts (m k : Nat) (ord : M175Order.Order) : Kept M30Bound.State Unit Unit :=
  (divide 3 gs (half m) lim.caps.inner k (first (ord (M46Allow.initial gs).facts)) (start₁ gs)).1

/-- The rest of `k'` divisions in the order `ord`, after `k` of them. -/
def go (m k k' : Nat) (ord : M175Order.Order) (b : Kept M30Bound.State Unit Unit) : Option (Kept M30Bound.State Unit Unit) :=
  let p := first (ord (M46Allow.initial gs).facts)
  (follow k p p).map fun q => (divide 3 gs (half m) lim.caps.inner (k' - k) q b).1

/-- **The order of the facts.** After three divisions in the other order other facts are there. `follow` says so. Whoever goes on from the wrong state ends with other facts, and with others left out. -/
theorem order : follow 3 (first (M46Allow.initial gs).facts) (first (M46Allow.initial gs).facts.reverse) = none ∧
    ((go 5 3 5 List.reverse (cuts 5 3 id)).map (·.held.st.facts) ≠ some (cuts 5 5 List.reverse).held.st.facts) ∧
    (go 5 3 5 List.reverse (cuts 5 3 List.reverse)).map (·.held.st.facts) = some (cuts 5 5 List.reverse).held.st.facts := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

/-- **The places for facts.** With three places the state after three divisions isn't the one with five. The test sees it. -/
theorem places : (cuts 5 3 id).held.st.facts ≠ (cuts 3 3 id).held.st.facts ∧ test₁ (few 6) { few 5 with facts := 3 } (cuts 5 3 id) = false ∧ test₁ (few 6) (few 5) (cuts 5 3 id) = true := by decide +kernel

/-- **The divisions that are left.** A search with two may not begin after three. It would have two lines too many. -/
theorem left : (cuts 5 3 id).held.st.lines.length = 6 ∧ (cuts 5 2 id).held.st.lines.length = 4 := by decide +kernel

/-- The marks are for five divisions, and the second search has two: it begins where the divisions begin, and its result is its own. -/
def ends {n : Nat} {gs : List Con} (r : M92Joint.Result n gs Unit Unit) : List Nat :=
  let a := r.first.ending
  [a.rounds, a.pivots, a.divisors, a.last.held.st.facts.length, a.last.held.st.lines.length] ++ (r.second.map fun b => b.ending.last.held.st.lines.length).toList

#guard ends (findFrom 3 gs id (few 6) (few 2) (findMarked 3 gs id (few 6) (few 5)).2) = ends (M175Order.runBy id 3 gs (few 2))

/-- **The steps that are left.** The work before the divisions takes some, and a search with fewer is stopped there, from the same state. -/
def arrives (fuel : Nat) : Option Nat := match M175Round.arrive (half 5) 3 gs lim.caps.inner .none 1 fuel 5 none (start₁ gs) with
  | .ok (left, _) => some (fuel - left)
  | .error _ => none

#guard arrives 500 = some 4
#guard arrives 4 = some 4
#guard arrives 3 = none

/-! ### The rows alone, and the facts alone -/

/-- The same guard twice: `1 ≤ 2x`. -/
def twice : List Con := [⟨1, [2], -1⟩, ⟨2, [2], -1⟩]

/-- The state after one division, of the guard that the order puts first. -/
def one (ord : M175Order.Order) : Kept M30Bound.State Unit Unit :=
  (divide 1 twice (M83Sums.firstHalf 1 twice 5 .sound) lim.caps.inner 1 (first (ord (M46Allow.initial twice).facts)) (start₁ twice)).1

/-- **Nothing tells these two states apart but their archives**: the facts are the same, in the same order and with the same sources. But the new line comes from guard 1 in one and from guard 2 in the other. So a rule that compares facts only may put other evidence in the place of the search's own. -/
theorem archive : (one id).held.st.facts = (one List.reverse).held.st.facts ∧ (one id).held.st.full = (one List.reverse).held.st.full ∧ (one id).held.st.lines ≠ (one List.reverse).held.st.lines := by decide +kernel

/-- **So `follow` compares the sources too.** By their rows alone these two divisions are the same. -/
theorem sources : (M46Allow.initial twice).facts.map (·.2) = (M46Allow.initial twice).facts.reverse.map (·.2) ∧
    follow 1 (first (M46Allow.initial twice).facts) (first (M46Allow.initial twice).facts.reverse) = none := ⟨by decide +kernel, rfl⟩

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M232Inside.findFrom_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms findFrom_same
/-- info: 'Cleap.Bridge.M232Inside.look_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms look_same
/-- info: 'Cleap.Bridge.M232Inside.arrive_again' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms arrive_again
/-- info: 'Cleap.Tests.M232Tests.no_rule_both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_rule_both
/-- info: 'Cleap.Tests.M232Tests.order' depends on axioms: [propext] -/
#guard_msgs in #print axioms order
/-- info: 'Cleap.Tests.M232Tests.places' depends on axioms: [propext] -/
#guard_msgs in #print axioms places
/-- info: 'Cleap.Tests.M232Tests.left' depends on axioms: [propext] -/
#guard_msgs in #print axioms left
/-- info: 'Cleap.Tests.M232Tests.archive' depends on axioms: [propext] -/
#guard_msgs in #print axioms archive
/-- info: 'Cleap.Tests.M232Tests.sources' does not depend on any axioms -/
#guard_msgs in #print axioms sources

end Cleap.Tests.M232Tests
