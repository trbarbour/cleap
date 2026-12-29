import Cleap.Bridge.M182Retry
import Cleap.Bridge.M182Second
import Cleap.Tests.M175Tests

/-!
# Cleap.Tests.M182Tests: clients of step M182's two results, and what they don't cover (step M182)

doc/TASK-LEAN-AFTER-1379.md M182; doc/reports/REPORT-M182.md. The limits are those of `#logic_neg_find`, with 1,024 bits for the last sum.
-/

open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (Row)
open Cleap.Bridge.M92Joint
open Cleap.Bridge.M145Equal (wider)
open Cleap.Bridge.M162Corner (Against)
open Cleap.Bridge.M175Order
open Cleap.Bridge.M175Round
open Cleap.Bridge.M182Second

namespace Cleap.Tests.M182Tests

open Cleap.Tests.M155Lost (usual crowd)

/-! ## A division of a division

`4a + 1 ≤ 4b ≤ 4a + 3`. Dividing the first one by 2, and what comes out by 2 again, gives `a + 1 ≤ b`. That is its division by 4. -/

def quarter : List Con := [⟨1, [4, -4], 1⟩, ⟨2, [-4, 4], -3⟩]

example : twice (guards quarter) (0, 2, 2) = divided (guards quarter) (0, 4) := divide_divide 2 2 _

theorem quarter_covers : ∀ q ∈ [(0, 2, 2)], Covers (guards quarter) [(0, 4)] q := fun q hq => by
  cases hq with
  | head => exact ⟨by decide, _, rfl, .inr (by decide)⟩
  | tail _ h => cases h

/-- **The contradiction uses the second division alone.** -/
theorem quarter_against : Against ((guards quarter).map (·.2) ++ [twice (guards quarter) (0, 2, 2)]) := by
  intro Y h hh hY hf
  have h1 := hf ([1, -1], 1) (by decide)
  have h2 := hf ([-4, 4], -3) (by decide)
  simp only [M162Corner.side, M162Corner.place, M87Exact.view] at h1 h2
  omega

/-- **A client of `deep_ends`**: the half ends by its second round. Nothing is run but the test of the two budgets for the one division by 4. -/
theorem quarter_ends {ν μ : Type} (w : Notes ν μ) (s : ν) (e : μ) :
    (∃ x, arrive (M83Sums.firstHalf 2 quarter 60 usual.early) 2 quarter usual.caps.inner w 7 2000 1000 none ⟨{ st := M46Allow.initial quarter }, s, e⟩ = .error x) ∨
      Way.shown (firstBy id 2 quarter usual w s e).ending.way :=
  deep_ends (lim := usual) (k := 6) (ds := [(0, 4)]) (qs := [(0, 2, 2)]) (fun _ _ h => h) (by decide) rfl (by decide +kernel) quarter_covers fun Y h hh hY hf =>
    quarter_against Y h hh hY fun r hr => hf r (by
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ (List.mem_append_left _ hr)
      · exact List.mem_append_right _ hr)

/-- Above the largest coefficient the division by that coefficient stands in: by 2 and by 5 is by 10, and the largest is 4. -/
example : Covers (guards quarter) [(0, 4)] (0, 2, 5) := ⟨by decide, _, rfl, .inr (by decide)⟩

/-- **The one division is needed.** Without it nothing stands in. -/
example : ¬ Covers (guards quarter) [(0, 2), (0, 3)] (0, 2, 2) := by
  rintro ⟨_, x, hx, h⟩
  cases hx
  revert h
  decide

/-- And one trial less than its place needs isn't enough: this is the unmet part of the condition. -/
example : reserved 128 3 56 (guards quarter) (guards quarter) (0, 4) = true ∧ reserved 128 2 56 (guards quarter) (guards quarter) (0, 4) = false := by decide +kernel

/-- Signs alone are left of a row above its largest coefficient, and the constant's. -/
example : M23Round.divide 5 ([4, -4], 1) = ([0, -1], 1) ∧ M23Round.divide 50 ([4, -4], 1) = ([0, -1], 1) := by decide

/-! ## The second search -/

/-- The command's limits (step M161). -/
def last : Limits := wider usual 128 1024

/-- The reply's first letter, and whether the first search ended with a miss that a second one is for. -/
def told : NegFind.Found × List M135Miss.Barrier → Char × Bool
  | (.yes _, bs) => ('y', M182Retry.missed bs)
  | (.no _, bs) => ('n', M182Retry.missed bs)
  | (.stopped _, bs) => ('-', M182Retry.missed bs)

/-- The command's search, and with the second one. -/
def both (n : Nat) (gs : List Con) : List (Char × Bool) := [told (M174Divide.look n gs last ()), told (M182Retry.look n gs last ())]

/-- A long guard before two short ones. The first search spends its divisions on the long one. -/
def behind : List Con := [⟨1, [0, 648769031518277971, -543968561229032240, 0], -310571468027375082⟩, ⟨2, [9, -8, 3, 8], -11⟩, ⟨3, [-9, -4, 0, 1], 11⟩]

/-- info: [('-', true), ('y', true)] -/
#guard_msgs in #eval both 4 behind

/-- **A point that the division of step M174 cost the search**: `back:417` of seed 1752. The second search has the guards as written. -/
def divided : List Con := [⟨1, [-6, 0, 3, 0, -4], 0⟩, ⟨2, [-3, -2, 9, 0, 1], -22⟩, ⟨3, [0, -5, 0, 5, 0], 11⟩, ⟨4, [0, 76552242045, 48953959470, -1033307149263, 629064521024], 3897087140743⟩]

/-- info: (true, [('-', true), ('y', true)]) -/
#guard_msgs in #eval ((M113Look.run 5 divided last).found.answers, both 5 divided)

/-- **`back:293` of step M155, and the 58 guards**: the first search answers, and nothing else is asked. -/
theorem kept {n : Nat} {gs : List Con} (h : ∀ why, (M174Divide.look n gs last ()).1 ≠ .stopped why) : M182Retry.look n gs last () = M174Divide.look n gs last () := M182Retry.look_keeps h

/-- info: [('y', false), ('y', false)] -/
#guard_msgs in #eval both 5 Cleap.Tests.M175Tests.back

/-- info: [('n', false), ('n', false)] -/
#guard_msgs in #eval both 4 crowd

/-- **Both stop**: `1981a + 182b + 315c + 354d = 6933`. -/
def purse : List Con := [⟨1, [1981, 182, 315, 354], -6933⟩, ⟨2, [-1981, -182, -315, -354], 6933⟩]

/-- info: [('-', true), ('-', true)] -/
#guard_msgs in #eval both 4 purse

/-- **A miss that isn't one of these**: this search ends at the limit for its steps too, and there is no second one. -/
def wide : List Con := [⟨1, [307, 918, 1684, 690, 865], -3489⟩, ⟨2, [-307, -918, -1684, -690, -865], 3489⟩]

/-- info: [('-', false), ('-', false)] -/
#guard_msgs in #eval both 5 wide

/-- The rule, for any division that wasn't tried. -/
example (l : M63Joined.Left) : M182Retry.missed [.facts, .divisor l] = true ∧ M182Retry.missed [.divisor l, .steps] = false ∧ M182Retry.missed [.facts, .rounds] = false := ⟨rfl, rfl, rfl⟩

/-! ## What the proofs rest on -/

/-- info: 'Cleap.Bridge.M182Second.deep_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deep_ends
/-- info: 'Cleap.Bridge.M182Second.deep_side' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deep_side
/-- info: 'Cleap.Bridge.M182Retry.look_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms M182Retry.look_keeps
/-- info: 'Cleap.Tests.M182Tests.quarter_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms quarter_ends

end Cleap.Tests.M182Tests
