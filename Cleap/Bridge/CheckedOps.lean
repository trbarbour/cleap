import Cleap.Bridge.CheckedOp
import Cleap.Bridge.CheckedPaired

/-!
# Cleap.Bridge.CheckedOps: the checked operations of the tests, registered (step V2.4)

`subP a b` (`a − b`, argument order of the condition) and `subQ b a` (the other order) both
compute `monus` (`Op2.eval`), proved once each.
-/

namespace Cleap.Bridge.CheckedOps

open Cleap.Std (N)
open Cleap.Tests (n)
open Cleap.Tests.Rigid (toNat)
open Cleap.Source (Op2)

theorem toNat_n : ∀ k, toNat (n k) = k
  | 0 => rfl
  | k + 1 => congrArg (· + 1) (toNat_n k)

theorem monus_isSome (a b : Nat) : b ≤ a ↔ (Op2.eval .monus a b).isSome = true := by
  show b ≤ a ↔ (if b ≤ a then some (a - b) else none).isSome = true
  by_cases h : b ≤ a
  · rw [ite_eq_left h]; exact ⟨fun _ => rfl, fun _ => h⟩
  · rw [ite_eq_right h]; exact ⟨fun h' => absurd h' h, fun h' => nomatch h'⟩

theorem monus_some {a b : Nat} (h : b ≤ a) : Op2.eval .monus a b = some (a - b) := ite_eq_left h

instance subP_monus : CheckedOp .monus N.zero N.succ (fun a b => toNat b ≤ toNat a)
    (fun a b h => Cleap.Tests.Precondition.subP a b h) :=
  ⟨⟨toNat, rfl, fun _ => rfl, fun a b => monus_isSome (toNat a) (toNat b),
    fun a b h => by rw [monus_some h]; exact congrArg some (toNat_n _).symm⟩⟩

instance subQ_monus : CheckedOp .monus N.zero N.succ (fun a b => toNat b ≤ toNat a)
    (fun a b h => CheckedPaired.subQ b a h) :=
  ⟨⟨toNat, rfl, fun _ => rfl, fun a b => monus_isSome (toNat a) (toNat b),
    fun a b h => by rw [monus_some h]; exact congrArg some (toNat_n _).symm⟩⟩

/-- info: 'Cleap.Bridge.CheckedOps.subP_monus' does not depend on any axioms -/
#guard_msgs in #print axioms subP_monus

end Cleap.Bridge.CheckedOps
