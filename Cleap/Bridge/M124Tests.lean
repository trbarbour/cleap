import Cleap.Bridge.M106Tests
import Cleap.Bridge.M124Retry

/-!
# Cleap.Bridge.M124Tests: a second search on the guards as they are (step M124)

doc/TASK-LEAN-AFTER-976.md M124 (PR 1017); doc/reports/REPORT-M124.md. The kernel runs the finder itself here. `scripts/m124` has the larger measurement.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M30Bound (Stop)
open Cleap.Bridge.M46Allow (Found Limits)
open Cleap.Bridge.M56Scale (changes)
open Cleap.Bridge.M106Order (find scan)
open Cleap.Bridge.M124Retry

namespace Cleap.Bridge.M124Tests

/-- A reply without its evidence: an exclusion, a point, or whether a divisor was missed, and why it stopped. -/
inductive Said where
  | excluded | point (y : List Nat) | stopped (short : Bool) (why : Stop)
  deriving DecidableEq

def said {n : Nat} {gs : List Con} : Found n gs → Said
  | .replied (.excluded ..) => .excluded
  | .replied (.point y ..) => .point y
  | .replied (.stopped why) => .stopped false why
  | .short _ why => .stopped true why

/-- The reply for two unknowns, what the first search used, and what the second one used. -/
def ask (p : Plan) (divisors : Nat) (gs : List Con) (steps : Nat := 1000) : Said × Used × Option Used :=
  let (r, s) := retry scan p { pivots := steps, divisors } 2 gs
  (said r, used s.first, s.second.map used)

/-! ## A lost point, with each plan -/

/-- `2a + 2b ≥ 9`, `b ≥ 3a`, whose point dividing loses (step M106's `lost_by_dividing`). -/
def lost : List Con := [⟨1, [-2, -2], 9⟩, ⟨2, [3, -1], 0⟩]

/-- **Each plan has the point again.** The first search uses 2 steps and 3 divisors, the division of the guard among them. The second one uses 6 steps and 3 divisors. -/
theorem recovered : [shared, reserved 4, reserved 2, extra].map (ask · 1000 lost) = List.replicate 4 (.point [0, 5], ⟨2, 3⟩, some ⟨6, 3⟩) := by decide +kernel

/-- **What the plans differ in.** With 3 divisors the first search leaves none, and the second one needs one: `shared` stops, and `extra` has the point. With 4 divisors `shared` has it too. -/
theorem divisor_short : (ask shared 3 lost).1 = .stopped true .closed ∧ (ask extra 3 lost).1 = .point [0, 5] ∧ (ask shared 4 lost).1 = .point [0, 5] := by decide +kernel

/-- The same with steps. Together the searches need 8. With 7 the second one stops, and a kept half is enough only if the first search needs less than the other half. -/
theorem steps_short : (ask shared 1000 lost 7).1 = .stopped false .pivots ∧ (ask extra 1000 lost 7).1 = .point [0, 5] ∧ (ask shared 1000 lost 8).1 = .point [0, 5] := by decide +kernel

/-! ## A displaced answer -/

/-- `2a ≤ 6b + 7`, `4a ≥ 4b + 3`. Both rows can be divided. -/
def tight : List Con := [⟨1, [2, -6], -7⟩, ⟨2, [-4, 4], 3⟩]

/-- **A kept part can displace an answer.** With 2 divisors `shared` and `extra` divide both rows and have a point after one step. If one of the two divisors is kept, only one row is
divided, and neither search has enough. -/
theorem displaced : ask shared 2 tight = (.point [1, 0], ⟨1, 2⟩, none) ∧ ask extra 2 tight = ask shared 2 tight ∧
    ask (reserved 2) 2 tight = (.stopped true .closed, ⟨2, 1⟩, some ⟨2, 1⟩) := by decide +kernel

/-- `10a = 10b + 5`, which has no solution. -/
def odd : List Con := [⟨1, [10, -10], -5⟩, ⟨2, [-10, 10], 5⟩]

theorem odd_excluded : (ask shared 2 odd).1 = .excluded ∧ (ask (reserved 2) 2 odd).1 = .excluded := by decide +kernel

/-! ## Primitive guards -/

/-- `a + b ≥ 5`, `b ≥ 3a`: nothing can be divided. **There is one search with the whole budget**, also if a part is to be kept. -/
theorem primitive : let gs : List Con := [⟨1, [-1, -1], 5⟩, ⟨2, [3, -1], 0⟩]
    changes 2 gs = 0 ∧ [shared, reserved 4, reserved 2, extra].map (ask · 2 gs) = List.replicate 4 (.stopped false .closed, ⟨2, 2⟩, none) := by decide +kernel

/-! ## Stops -/

/-- **A stop doesn't hide what the first search missed**, a divisor or a limit, where the second search ends with nothing new. The other way round it is the same. -/
theorem not_hidden : (together (.short ⟨.row 0, 7⟩ .closed) (.replied (.stopped .closed)) : Found 2 lost) = .short ⟨.row 0, 7⟩ .closed ∧
    [Stop.pivots, .rounds, .facts, .closed].map (fun why => said (together (.replied (.stopped why)) (.replied (.stopped .closed)) : Found 2 lost)) =
      [.stopped false .pivots, .stopped false .rounds, .stopped false .facts, .stopped false .closed] ∧
    [Stop.pivots, .rounds, .facts, .closed].map (fun why => said (together (.replied (.stopped .closed)) (.replied (.stopped why)) : Found 2 lost)) =
      [.stopped false .pivots, .stopped false .rounds, .stopped false .facts, .stopped false .closed] := ⟨rfl, rfl, rfl⟩

/-! ## On requests -/

/-- The point of the second search is evidence for a result of the original term. -/
theorem request_result : ∃ v, Total v ∧ Derives .nil (query 2 [([-2, -2], 9), ([3, -1], 0)]) v :=
  seek_result (o := scan) (p := shared) (lim := {}) (by decide +kernel) (by decide +kernel)

/-- And an exclusion of the first search excludes the original term. -/
theorem request_excluded : Excl .nil (query 2 [([10, -10], -5), ([-10, 10], 5)]) := seek_excl (o := scan) (p := shared) (lim := {}) (by decide +kernel)

/-! ## Axioms -/
/--
info: 'Cleap.Bridge.M124Retry.shared_keeps' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M124Retry.shared_keeps
/--
info: 'Cleap.Bridge.M124Retry.extra_keeps' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M124Retry.extra_keeps
/--
info: 'Cleap.Bridge.M124Retry.extra_covers' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M124Retry.extra_covers
/--
info: 'Cleap.Bridge.M124Retry.retry_covers' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M124Retry.retry_covers
/--
info: 'Cleap.Bridge.M124Retry.retry_primitive' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M124Retry.retry_primitive
/--
info: 'Cleap.Bridge.M124Retry.closed_both' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M124Retry.closed_both
/--
info: 'Cleap.Bridge.M124Retry.spent_keeping' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M124Retry.spent_keeping
/--
info: 'Cleap.Bridge.M124Retry.spent_extra' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M124Retry.spent_extra
/--
info: 'Cleap.Bridge.M124Retry.seek_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M124Retry.seek_excl
/--
info: 'Cleap.Bridge.M124Retry.seek_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M124Retry.seek_result
/--
info: 'Cleap.Bridge.M124Tests.displaced' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms displaced
/--
info: 'Cleap.Bridge.M124Tests.recovered' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms recovered

end Cleap.Bridge.M124Tests
