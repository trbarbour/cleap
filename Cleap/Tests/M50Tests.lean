import Cleap.Bridge.M50Numbers
import Cleap.Bridge.M21Client

/-!
# Cleap.Tests.M50Tests: small and very large numbers, checked on one term (step M50)

doc/reports/REPORT-M50.md. One term shape with its bounds as parameters. The numbers go from 0 to 10^30, and the kernel decides each by the check in binary.
-/

namespace Cleap.Tests.M50Tests

open Cleap.Source (Val Env Total Derives Tm)
open Cleap.Bridge.M21Client (query)
open Cleap.Bridge.M40Point (recoverAny given)
open Cleap.Bridge.M50Numbers
open Cleap.Bridge.AnyWitness (firstFail? valueAt?)

/-- `let c, b, a; m ≤ a &> a ≤ b &> 2b ≤ c &> c ≤ 2m + d &> a`: with `d = 0` only `a = b = m` and `c = 2m` are left. -/
abbrev chain (m d : Nat) : Tm [] .nat := query 3 [([-1, 0, 0], m), ([1, -1, 0], 0), ([0, 2, -1], 0), ([0, 0, 1], -(2 * m + d : Nat))]

/-- The numbers, outermost binder first. -/
abbrev point (m : Nat) : List Nat := [2 * m, m, m]

/-! ## Accepted -/

theorem zero : Derives .nil (chain 0 0) (.ofNat 0) := valueResult (us := point 0) Reads.nil (by decide +kernel)

/-- Both sides of 30,000, where step M40 saw the check slow down. -/
theorem below : Derives .nil (chain 29999 0) (.ofNat 29999) := valueResult (us := point 29999) Reads.nil (by decide +kernel)
theorem above : Derives .nil (chain 30001 0) (.ofNat 30001) := valueResult (us := point 30001) Reads.nil (by decide +kernel)

theorem power : Derives .nil (chain (2 ^ 64) 0) (.ofNat (2 ^ 64)) := valueResult (us := point (2 ^ 64)) Reads.nil (by decide +kernel)

/-- **A number that no memory could hold as successors.** The claim is about the source's own value. -/
theorem huge : Derives .nil (chain (10 ^ 30) 0) (.ofNat (10 ^ 30)) := valueResult (us := point (10 ^ 30)) Reads.nil (by decide +kernel)

theorem huge_any : ∃ v, Total v ∧ Derives .nil (chain (10 ^ 30) 0) v := anyResult (us := point (10 ^ 30)) Reads.nil (by decide +kernel)

/-- The reply of step M40 for it, which that check couldn't compute. -/
theorem huge_found : (recoverAny (given [10 ^ 30, 10 ^ 30, 2 * 10 ^ 30]) .nil (chain (10 ^ 30) 0)).isFound = true := by
  rw [recoverAny_given Reads.nil]
  decide +kernel

/-! ## Refused, at the right guard -/

/-- One too few. The first guard is named, and by `firstFail?_eq` step M40's check names the same. -/
theorem off_by_one : firstFail? (point (10 ^ 30 - 1)) .nil (chain (10 ^ 30) 0) = some 1 := by
  rw [firstFail?_eq Reads.nil]
  decide +kernel

/-- The same numbers with two unknowns exchanged. -/
theorem wrong_order : firstFail? [10 ^ 30, 10 ^ 30, 2 * 10 ^ 30] .nil (chain (10 ^ 30) 0) = some 2 := by
  rw [firstFail?_eq Reads.nil]
  decide +kernel

/-- A guard that holds up to the number before, and fails only at the largest. -/
theorem last_guard : firstFail? (point (10 ^ 30)) .nil (chain (10 ^ 30 - 1) 1) = some 4 ∧
    firstFail? (point (10 ^ 30 - 1)) .nil (chain (10 ^ 30 - 1) 1) = none := by
  rw [firstFail?_eq Reads.nil, firstFail?_eq Reads.nil]
  decide +kernel

/-- Too few numbers give no result. -/
theorem too_few : valueAt? [2 * 10 ^ 30, 10 ^ 30] .nil (chain (10 ^ 30) 0) = none := by
  rw [valueAt?_eq Reads.nil, show numberAt? [2 * 10 ^ 30, 10 ^ 30] .nil (chain (10 ^ 30) 0) = none by decide +kernel]
  rfl

/-- Another value than the result. -/
theorem other_value : numberAt? (point (10 ^ 30)) .nil (chain (10 ^ 30) 0) ≠ some (10 ^ 30 + 1) := by decide +kernel

/-! ## An input that is a number -/

/-- `let a; p ≤ a &> a ≤ p &> a`, at a public `p` of 10^30. **The input is read as a number, and not counted.** -/
def above_input : Tm [.nat] .nat := .let_ .free (.guard (.atom .le [(-1, .here), (1, .there .here)] 0) (.guard (.atom .le [(1, .here), (-1, .there .here)] 0) (.var .here)))

theorem at_input : Derives (.cons (.ofNat (10 ^ 30)) .nil) above_input (.ofNat (10 ^ 30)) :=
  valueResult (us := [10 ^ 30]) (Reads.number Reads.nil (10 ^ 30)) (by decide +kernel)

/-- An input that isn't defined has no number, and an unknown that it bounds has no result. -/
theorem at_undefined : numberAt? [0] (read (.cons .bot .nil)) above_input = none := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M50Numbers.valueAt?_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms valueAt?_eq
/-- info: 'Cleap.Bridge.M50Numbers.firstFail?_eq' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms firstFail?_eq
/-- info: 'Cleap.Bridge.M50Numbers.reachOk_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reachOk_eq
/-- info: 'Cleap.Bridge.M50Numbers.recoverAny_given' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms recoverAny_given
/-- info: 'Cleap.Tests.M50Tests.huge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms huge
/-- info: 'Cleap.Tests.M50Tests.huge_found' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms huge_found
/-- info: 'Cleap.Tests.M50Tests.last_guard' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms last_guard

end Cleap.Tests.M50Tests
