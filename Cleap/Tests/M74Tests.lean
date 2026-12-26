import Cleap.Bridge.M21Client
import Cleap.Bridge.M74Inputs

/-!
# Cleap.Tests.M74Tests: public inputs of 10^30 (step M74)

doc/reports/REPORT-M74.md. A term with two public numbers, `lo` and `hi`: `let a; lo ≤ a &> a ≤ hi &> a`. The kernel decides each claim, and no claim changes the source's values.
-/

namespace Cleap.Tests.M74Tests

open Cleap.Source (Ctx Var Val Env Derives Tm)
open Cleap.Bridge.M74Inputs
open Cleap.Bridge.M50Numbers
open Cleap.Bridge.AnyWitness (firstFail?)

/-- A sum that must be at most 0, before the rest. -/
abbrev guarded {Γ : Ctx} (ts : List (Int × Var Γ .nat)) (e : Tm Γ .nat) : Tm Γ .nat := .guard (.atom .le ts 0) e

/-- `lo ≤ a &> a ≤ hi &> a`, under the public `hi` (nearest) and `lo`. -/
def between : Tm [.nat, .nat] .nat :=
  .let_ (a := .nat) .free (guarded [(1, .there (.there .here)), (-1, .here)] (guarded [(1, .here), (-1, .there .here)] (.var .here)))

/-- The inputs, `lo` first. -/
def inputs (lo hi : Nat) : Supplied [.nat, .nat] := (Supplied.nil.add lo).add hi

/-- **The claim is about the source's own values.** -/
theorem accepted : Derives (.cons (.ofNat (2 * 10 ^ 30)) (.cons (.ofNat (10 ^ 30)) .nil)) between (.ofNat (10 ^ 30)) :=
  (inputs (10 ^ 30) (2 * 10 ^ 30)).value (us := [10 ^ 30]) (by decide +kernel)

/-- With the inputs exchanged the first guard is named, by the check in successors too, though nobody could run that one. -/
theorem swapped : firstFail? [10 ^ 30] (inputs (2 * 10 ^ 30) (10 ^ 30)).env between = some 1 := by
  rw [Supplied.same_refusal]; decide +kernel

/-- Only the last guard fails, by one. -/
theorem last : firstFail? [10 ^ 30 + 1] (inputs 0 (10 ^ 30)).env between = some 2 := by
  rw [Supplied.same_refusal]; decide +kernel

/-- An input that no guard reads: here `hi`, as large as the others are small. -/
theorem unread : Derives (inputs 2 (10 ^ 30)).env (.let_ (a := .nat) .free (guarded [(1, .there (.there .here)), (-1, .here)] (.var .here))) (.ofNat 3) :=
  (inputs 2 (10 ^ 30)).value (us := [3]) (by decide +kernel)

/-- info: 'Cleap.Tests.M74Tests.accepted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms accepted
/-- info: 'Cleap.Tests.M74Tests.swapped' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms swapped

end Cleap.Tests.M74Tests
