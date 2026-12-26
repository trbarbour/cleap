import Cleap.Bridge.M51Tests
import Cleap.Bridge.M75Once

/-!
# Cleap.Bridge.M75Tests: the first half of step M51's finder, run once (step M75)

doc/TASK-LEAN-AFTER-754.md M75; doc/reports/REPORT-M75.md. The kernel runs both finders here. `scripts/m75` counts the runs in the compiled program.
-/

open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M30Bound (Reply Work Stop)
open Cleap.Bridge.M34Tests (nested two)
open Cleap.Bridge.M51Tests (Shown shown dominance)
open Cleap.Bridge.M51Retire (Limits first)
open Cleap.Bridge.M75Once

namespace Cleap.Bridge.M75Tests

/-- What a client sees: the reply, and rounds and simplex steps. -/
def seen (lim : Limits) (n : Nat) (s : Guards) : Shown × Nat × Nat :=
  let r := seek lim .nil (query n s)
  (shown r.1, r.2.1.rounds, r.2.1.pivots)

/-- The simplex steps of each run of the first half, in step M51's program and in this one. -/
def paid (lim : Limits) (n : Nat) (s : Guards) : List Nat × List Nat :=
  let (n, gs) := system (numIx .nil) 0 (query n s)
  ((original lim n gs (logged lim n gs)).runs.map (·.pivots), (once lim n gs (logged lim n gs)).runs.map (·.pivots))

/-! ## Each way to the end -/

/-- `a + 1 ≤ 0`, and `1 ≤ a` with `a ≤ 2`. -/
def never : Guards := [([1], 1)]
def few : Guards := [([-1], 1), ([1], -2)]

/-- **The first half has the answer**: an exclusion, two solutions. Step M51's program still runs it again. -/
theorem immediate :
    seen {} 1 never = (.excluded 1, 0, 0) ∧ paid {} 1 never = ([0, 0], [0]) ∧
    seen {} 1 few = (.point [1], 0, 1) ∧ paid {} 1 few = ([1, 1], [1]) ∧
    seen {} 2 (M41Tests.loosened 0) = (.point [1, 1], 1, 9) ∧ paid {} 2 (M41Tests.loosened 0) = ([9, 9], [9]) := by decide +kernel

/-- **The second half has it**: an exclusion and a solution. The report of 21 steps is right for one run of the first half. Step M51's program does 30. -/
theorem fallback :
    seen (dominance 5) 2 nested = (.excluded 5, 2, 21) ∧ paid (dominance 5) 2 nested = ([9, 9], [9]) ∧
    seen (dominance 4) 3 M30Tests.solvable = (.point [6, 3, 0], 2, 9) ∧ paid (dominance 4) 3 M30Tests.solvable = ([4, 4], [4]) := by decide +kernel

/-- **Neither has it**, for each of the limits. -/
theorem stops :
    seen (dominance 4) 2 nested = (.stopped .facts, 2, 30) ∧
    seen { dominance 5 with pivots := 20 } 2 nested = (.stopped .pivots, 2, 20) ∧
    seen { dominance 5 with rounds := 1 } 2 nested = (.stopped .rounds, 2, 13) ∧
    seen { dominance 5 with archive := 5 } 2 nested = (.archive, 2, 30) ∧
    paid { dominance 5 with pivots := 20 } 2 nested = ([9, 9], [9]) ∧
    paid { dominance 5 with rounds := 1 } 2 nested = ([4, 4], [4]) := by decide +kernel

/-! ## A client -/

theorem nested_excl : Excl .nil (query 2 nested) := seek_excl (lim := dominance 5) (by decide +kernel)

theorem solvable_result : ∃ v, Total v ∧ Derives .nil (query 3 M30Tests.solvable) v :=
  seek_result (lim := dominance 4) (by decide +kernel) (by decide +kernel)

/-- `a = 2` for the value 3: there is no such result. -/
theorem value_excl : ¬ Derives .nil (query 1 two) (.ofNat 3) :=
  seekValue_excl (lim := {}) (by decide +kernel) (by decide)

/-! ## A repair that isn't one -/

section Broken

variable (lim : Limits) (n : Nat) (gs : List Con)

/-- **The first half runs once, and its work is forgotten**: the second half starts with all the simplex steps. -/
def forgetful : Result n gs := match first lim n gs with
  | (.stopped _, w) => closing lim n gs w (rest lim n gs { w with pivots := 0 })
  | r => join lim n gs r

/-- The reply of a finder, and the simplex steps that it reports. -/
def ends (finder : ∀ n gs, Result n gs) (n : Nat) (s : Guards) : Shown × Nat :=
  let r := finder (system (numIx .nil) 0 (query n s)).1 (system (numIx .nil) 0 (query n s)).2
  (shown r.1, r.2.1.pivots)

end Broken

/-- **So one run isn't enough as a test.** This one answers where the limit of 20 steps stops step M51: it does 9 and 12 steps and reports 12. -/
theorem forgetful_differs :
    ends (forgetful { dominance 5 with pivots := 20 }) 2 nested = (.excluded 5, 12) ∧ ends (find { dominance 5 with pivots := 20 }) 2 nested = (.stopped .pivots, 20) := by
  decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M75Once.find_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M75Once.find_same
/--
info: 'Cleap.Bridge.M75Once.original_value' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M75Once.original_value
/--
info: 'Cleap.Bridge.M75Once.once_value' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M75Once.once_value
/--
info: 'Cleap.Bridge.M75Once.original_runs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M75Once.original_runs
/--
info: 'Cleap.Bridge.M75Once.once_runs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M75Once.once_runs
/--
info: 'Cleap.Bridge.M75Once.seek_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M75Once.seek_excl
/--
info: 'Cleap.Bridge.M75Once.seekValue_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M75Once.seekValue_excl
/--
info: 'Cleap.Bridge.M75Once.seek_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M75Once.seek_result

end Cleap.Bridge.M75Tests
