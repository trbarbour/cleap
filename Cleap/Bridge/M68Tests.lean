import Cleap.Bridge.M43Tests
import Cleap.Bridge.M68Thin

/-!
# Cleap.Bridge.M68Tests: which failures can be used again, and which can't (step M68)

doc/TASK-LEAN-AFTER-726.md M68; doc/reports/REPORT-M68.md. As in `M43Tests`, `a` is the first unknown and stays, `t` is at 1 and `s` at 2. A guard is its
coefficients and its constant.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M43Order
open Cleap.Bridge.M43Tests (rows Said said told atLeastTwo)
open Cleap.Bridge.M68Reuse
open Cleap.Bridge.M68Thin

namespace Cleap.Bridge.M68Tests

/-- A search without a result, as the theorems take it. -/
theorem exhausted {pol : Policy} {t : Reach} {limit links n u w l : Nat} {hidden : List Nat} {rs : List Row}
    (h : (told (find pol t limit links n hidden rs).1, (find pol t limit links n hidden rs).2) = (.exhausted u w, l)) :
    find pol t limit links n hidden rs = (.exhausted u w, l) := by
  generalize find pol t limit links n hidden rs = e at h ⊢
  obtain ⟨r, l'⟩ := e
  cases r <;> cases h
  rfl

theorem ended {ε α : Type} : ∀ {x : Except ε α}, x.toBool = true → ∃ a, x = .ok a
  | .ok a, _ => ⟨a, rfl⟩

/-! ## A failure that is used again -/

/-- `2t ≤ a` and `s ≤ t`. -/
def halves : Guards := [([-1, 2, 0], 0), ([0, -1, 1], 0)]
/-- The same rows in the other order, with other constants, and with `t ≤ s` between them. -/
def more : Guards := [([0, -1, 1], 7), ([0, 1, -1], 0), ([-1, 2, 0], -4)]

theorem halves_fails : said inOrder .all 3 [1, 2] halves = (.exhausted 2 0, 1) := by decide +kernel

theorem halves_within : Within (lefts (rows 3 halves)) (lefts (rows 3 more)) := by
  have h1 : lefts (rows 3 halves) = [[-1, 2, 0], [0, -1, 1]] := by decide +kernel
  have h2 : lefts (rows 3 more) = [[0, -1, 1], [0, 1, -1], [-1, 2, 0]] := by decide +kernel
  rw [h1, h2]; exact ⟨_, .swap _ _ _, .cons_cons _ (.cons _ (.refl _))⟩

/-- **No order for `more`, with any limit, without a search.** No unknown was refused for the number of rows. -/
theorem more_fails (limit : Nat) {order : List Nat} (h : order.Perm [1, 2]) : ¬ ∃ r, M35Chain.run limit 3 order (rows 3 more) = .ok r :=
  find_reuse_any (exhausted (pol := inOrder) (limit := 100) (links := 100) halves_fails) halves_within.subset h

/-- The search agrees. -/
theorem more_said : (said inOrder .all 3 [1, 2] more).1 = .exhausted 2 0 := by decide +kernel

/-- **It says nothing about the solutions**: `halves` has one. -/
theorem halves_holds : Holds (rows 3 halves) [0, 0, 0] := by unfold Holds; decide +kernel

/-! ## The limit on rows -/

/-- **A failure within 5 rows, and an order within 6.** One unknown was refused for its rows, and the reply counts it. -/
theorem limit_matters : (said inOrder .all 3 [1, 2] atLeastTwo 5).1 = .exhausted 1 1 ∧
    (said inOrder .all 3 [1, 2] atLeastTwo 6).1 = .order [2, 1] [2, 1] [([-1], 0), ([-1], 1), ([-1], 0), ([-1], 1), ([-1], 1), ([-1], 2)] := by decide +kernel

/-- So a failure with one limit is no failure with a larger one, even for the same rows. -/
theorem no_larger_limit : ¬ ∀ {limit limit' links n u w l : Nat} {hidden order : List Nat} {rs : List Row},
    find inOrder .all limit links n hidden rs = (.exhausted u w, l) → limit ≤ limit' → order.Perm hidden → ¬ ∃ r, M35Chain.run limit' n order rs = .ok r := fun h =>
  h (limit := 5) (limit' := 6) (links := 100) (n := 3) (rs := rows 3 atLeastTwo) (exhausted (u := 1) (w := 1) (l := 2) (by decide +kernel)) (by decide) (List.Perm.swap 1 2 [])
    (ended (by decide +kernel))

/-- **A row twice counts twice here**: with `1 ≤ s` a second time 6 rows aren't enough. So the same rows without the repetition are no list with more rows, though each
of the first is among the second. -/
theorem repeated : (said inOrder .all 3 [1, 2] (atLeastTwo ++ [([0, 0, -1], 1)]) 6).1 = .exhausted 1 1 ∧
    (∀ r ∈ rows 3 (atLeastTwo ++ [([0, 0, -1], 1)]), r ∈ rows 3 atLeastTwo) := by decide +kernel

/-! ## What else a failure depends on -/

/-- `2s ≤ t`. -/
def double : Guards := [([0, -1, 2], 0)]

/-- **The unknowns to take out**: `s` alone can't go, and after `t` it can, since `t` takes its only row along. -/
theorem other_unknowns : (said inOrder .all 3 [2] double).1 = .exhausted 1 0 ∧ (said inOrder .all 3 [2, 1] double).1 = .order [1, 2] [1, 1] [] := by decide +kernel

/-- **The greedy search** fails for `atLeastTwo`. With `t ≤ a` added it takes the other unknown first and finds an order. So its failures can't be used again. -/
theorem greedy_differs : (said fewest .one 3 [2, 1] atLeastTwo).1 = .exhausted 1 0 ∧
    ∃ out, (said fewest .one 3 [2, 1] (atLeastTwo ++ [([-1, 1, 0], 0)])).1 = .order [2, 1] [2, 1] out :=
  ⟨by decide +kernel, _, by rfl⟩

/-- **A search that ran out of links** isn't a failure. -/
theorem links_differ : (said inOrder .all 3 [1, 2] atLeastTwo 100 1).1 = .links ∧ (said inOrder .all 3 [1, 2] atLeastTwo 6 3).1 ≠ .links := by decide +kernel

/-- **Fewer rows**: `halves` fails, and `s ≤ t` alone doesn't. -/
theorem not_backwards : ∃ xs places out, (said inOrder .all 3 [1, 2] [([0, -1, 1], 0)]).1 = .order xs places out := ⟨_, _, _, by rfl⟩

/-! ## After thinning -/

/-- The last rows, if step M42's driver comes to the end. -/
def thin (R : M42Thin.Rule) (n : Nat) (order : List Nat) (s : Guards) (limit : Nat := 100) : Option (List Row) :=
  match M42Thin.run R limit n order (rows n s) with
  | .ok r => some r.out
  | .error _ => none

/-- `1 ≤ a + 2t`. -/
def weak : Guards := [([-1, -2], 1)]

/-- **A stronger row takes the obstruction away.** `t` can't go because of the 2. The new guard `1 ≤ a + t` implies the old one, `pointwise` leaves the old one out, and then
`t` can go. So after this thinning more rows can help, and a failure can't be used again. -/
theorem stronger_helps : thin M42Thin.pointwise 2 [1] weak = none ∧ thin M42Thin.pointwise 2 [1] (weak ++ [([-1, -1], 1)]) = some [] := by decide +kernel

/-- **The rule `simple` keeps the old row here**, and refuses. -/
theorem simple_refuses : thin M42Thin.simple 2 [1] (weak ++ [([-1, -1], 1)]) = none := by decide +kernel

/-- **It takes `1 ≤ a + 2t` out for `2 ≤ a + 2t`**, and the 2 is still there. By the theorem, for any rows beside it. -/
theorem simple_reuse (rs : List Row) (limit : Nat) (hl : limit ≤ 100) : ¬ ∃ r, M42Thin.run M42Thin.simple limit 2 [1] (([-1, -2], 2) :: rs) = .ok r :=
  thin_reuse (limit := 100) (fewer := rows 2 weak)
    (fun ⟨r, hr⟩ => by have h : thin M42Thin.simple 2 [1] weak = none := by decide +kernel
                       unfold thin at h; rw [hr] at h; cases h)
    (fun r hr => ⟨_, .head _, by
      have e : rows 2 weak = [([-1, -2], 1)] := by decide +kernel
      rw [e] at hr; cases hr with
      | head => exact ⟨rfl, by decide⟩
      | tail _ h => cases h⟩) hl

/-- **There the constants matter**: `0 ≤ a + 2t` always holds and goes, so the rows without the old constants can come to the end. Step M35 keeps it and refuses. -/
theorem constants : thin M42Thin.simple 2 [1] [([-1, -2], 0)] = some [] ∧ (said inOrder .all 2 [1] [([-1, -2], 0)]).1 = .exhausted 1 0 := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M68Reuse.go_goes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M68Reuse.go_goes

/-- info: 'Cleap.Bridge.M68Reuse.goes_fewer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M68Reuse.goes_fewer

/-- info: 'Cleap.Bridge.M68Reuse.find_reuse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M68Reuse.find_reuse

/-- info: 'Cleap.Bridge.M68Reuse.find_reuse_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M68Reuse.find_reuse_any

/-- info: 'Cleap.Bridge.M68Reuse.find_again' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M68Reuse.find_again

/-- info: 'Cleap.Bridge.M68Thin.thin_reuse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M68Thin.thin_reuse

/-- info: 'Cleap.Bridge.M68Tests.more_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M68Tests.more_fails

/-- info: 'Cleap.Bridge.M68Tests.no_larger_limit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M68Tests.no_larger_limit

/-- info: 'Cleap.Bridge.M68Tests.simple_reuse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M68Tests.simple_reuse

end Cleap.Bridge.M68Tests
