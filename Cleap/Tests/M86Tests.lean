import Cleap.Bridge.M86Point
import Cleap.Bridge.M21Client

/-!
# Cleap.Tests.M86Tests: a point checked under a limit on its numbers (step M86)

doc/reports/REPORT-M86.md. The kernel evaluates each reply. A product that `wide` avoids would have more digits than any memory holds, so a test that ends shows that it isn't made.
-/

namespace Cleap.Tests.M86Tests

open Cleap.Source (Val Env Derives Tm Var)
open Cleap.Bridge.M21Client (query)
open Cleap.Bridge.M50Numbers
open Cleap.Bridge.M86Point

/-! ## A minimal client -/

/-- `let b, a; 3a + 5b ≤ 31 &> 31 ≤ 3a + 5b &> a`, whose result at `b = 5`, `a = 2` is 2. -/
abbrev sum : Tm [] .nat := query 2 [([3, 5], -31), ([-3, -5], 31)]

theorem client : Derives .nil sum (.ofNat 2) := check_derives (limit := 64) (us := [5, 2]) Reads.nil (by decide +kernel)

/-- **Swapped numbers are refused**, by the second guard, since 3 · 5 + 5 · 2 is only 25. -/
theorem swapped : check 64 [2, 5] .nil sum = .done (.guard 2) := by decide +kernel

/-- Too few numbers, and too many. -/
theorem count : check 64 [5] .nil sum = .done .unread ∧ check 64 [5, 2, 0] .nil sum = .done .unread := by decide +kernel

/-! ## Where the limit lies -/

/-- The sum needs seven digits at most by the estimate, and 31 has five. **One below its need there is no verdict, and from there on always this one.** -/
theorem edge : need [5, 2] .nil sum = 7 ∧ check 6 [5, 2] .nil sum = .wide (.guard 1) 7 ∧ check 7 [5, 2] .nil sum = .done (.value 2) := by decide +kernel

theorem from_edge {limit : Nat} (h : 7 ≤ limit) : check limit [5, 2] .nil sum = .done (.value 2) := check_more edge.2.2 h

/-- The numbers that were made, in the order of the source. -/
theorem numbers : made 7 [5, 2] .nil sum = [0, -31, 6, 31, 25, 25, 0, 31, -6, -31, -25, -25, 2, 0, 2, 2] ∧ made 6 [5, 2] .nil sum = [] := by decide +kernel

/-! ## Large numbers -/

def big : Nat := 2 ^ 1000

/-- `2^1000 · a ≤ 2^1000 · b &> a`. -/
abbrev cancel : Tm [] .nat := query 2 [([(big : Int), -(big : Int)], 0)]

/-- **Large cancellation.** The sum is 0, and its products have 1,020 digits. The limit is on what is made and not on what is left. -/
theorem cancellation : check 1000 [2 ^ 19, 2 ^ 19] .nil cancel = .wide (.guard 1) 1020 ∧ check 1020 [2 ^ 19, 2 ^ 19] .nil cancel = .done (.value (2 ^ 19)) := by decide +kernel

/-- Exchanged numbers of a different size need the same digits, and get another verdict once there is room. -/
theorem exchanged : check 1000 [2 ^ 19, 1] .nil cancel = .wide (.guard 1) 1020 ∧ check 1000 [1, 2 ^ 19] .nil cancel = .wide (.guard 1) 1020 ∧
    check 1020 [2 ^ 19, 1] .nil cancel = .done (.value 1) ∧ check 1020 [1, 2 ^ 19] .nil cancel = .done (.guard 1) := by decide +kernel

/-- `a ≤ 7 &> a`, with a `b` that nothing reads. -/
abbrev unread : Tm [] .nat := query 2 [([1, 0], -7)]

/-- **A number that no guard reads doesn't count**, and one with the coefficient 0 doesn't either. -/
theorem unread_number : check 4 [2 ^ 100000, 5] .nil unread = .done (.value 5) := by decide +kernel

/-- `let a; a ≤ 7 &> a` at a public input that the term doesn't read. -/
theorem unread_input : check 4 [5] (.cons (some (2 ^ 100000)) .nil) (.let_ .free (.guard (.atom .le [(1, .here)] (-7)) (.var .here)) : Tm [.nat] .nat) = .done (.value 5) := by
  decide +kernel

/-- `a ≤ 7 &> 0 · b ≤ 0 &> a` written with the coefficient 0. -/
theorem zero_coefficient : check 4 [2 ^ 100000, 5] .nil (.let_ .free (.let_ .free (.guard (.atom .le [(1, .here), (0, .there .here)] (-7)) (.var .here)))) = .done (.value 5) := by
  decide +kernel

/-- Zero is a number as well: a coefficient that is large counts only where the unknown isn't 0. -/
theorem zero_number : check 4 [0] .nil (query 1 [([(2 ^ 100000 : Nat)], 0)]) = .done (.value 0) ∧
    check 4 [1] .nil (query 1 [([(2 ^ 100000 : Nat)], 0)]) = .wide (.guard 1) 100001 := by decide +kernel

/-! ## An earlier refusal -/

/-- `a ≤ 1 &> 2^(10^6) · b ≤ 0 &> a`. -/
abbrev late : Tm [] .nat := query 2 [([1, 0], -1), ([0, (2 ^ 1000000 : Nat)], 0)]

/-- **A huge late guard doesn't hide an earlier refusal**, and an earlier guard that holds leads to it. -/
theorem late_guard : check 64 [2 ^ 1000000, 2] .nil late = .done (.guard 1) ∧ check 64 [2 ^ 1000000, 1] .nil late = .wide (.guard 2) 2000001 := by decide +kernel

/-- Where the wide guard is first, the later refusal isn't known: the reply says so by its place, and step M50 names the later guard. -/
theorem early_wide : check 64 [2 ^ 1000, 2] .nil (query 2 [([0, -(2 ^ 1000 : Nat)], 0), ([1, 0], -1)]) = .wide (.guard 1) 2001 ∧
    verdict [2 ^ 1000, 2] .nil (query 2 [([0, -(2 ^ 1000 : Nat)], 0), ([1, 0], -1)]) = .guard 2 := by decide +kernel

/-! ## The result, and inputs without a number -/

/-- The result is a sum too, here of one term. No guard comes before it. -/
theorem wide_result : check 64 [2 ^ 1000] .nil (query 1 []) = .wide .result 1001 := by decide +kernel

/-- An input that isn't defined makes the guard fail that reads it, and none of its products is made. -/
theorem undefined_input : check 64 [1] (.cons none .nil)
    (.let_ .free (.guard (.atom .le [((2 ^ 1000 : Nat), .here), (1, .there .here)] 0) (.var .here)) : Tm [.nat] .nat) = .done (.guard 1) := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M86Point.check_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms check_done
/-- info: 'Cleap.Bridge.M86Point.check_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms check_first
/-- info: 'Cleap.Bridge.M86Point.check_need' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms check_need
/-- info: 'Cleap.Bridge.M86Point.made_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms made_fits
/-- info: 'Cleap.Bridge.M86Point.load_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms load_tight
/-- info: 'Cleap.Bridge.M86Point.load_given' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms load_given
/-- info: 'Cleap.Tests.M86Tests.client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms client

end Cleap.Tests.M86Tests
