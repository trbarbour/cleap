import NatRecursion.Candidate
import NatRecursion.Unique

/-!
# The candidate and the stock operator agree

Audited apart from the general law: whatever axiom the stock operator needs, this theorem needs.
-/

namespace NatRecursion

/-- The reviewed operator, as a function of its motive, its point and its step. -/
@[reducible] noncomputable def reviewed {motive : Nat → Sort u} (n : Nat)
    (ind : ∀ n, (∀ m, m < n → motive m) → motive n) : motive n := @NatRecursion.strongRecOn motive n ind

/-- Core's. -/
@[reducible] noncomputable def stock {motive : Nat → Sort u} (n : Nat)
    (ind : ∀ n, (∀ m, m < n → motive m) → motive n) : motive n := @Nat.strongRecOn motive n ind

theorem reviewed_unfolds : Unfolds.{u} reviewed := fun n ind => NatRecursion.strongRecOn_eq ind n

theorem stock_unfolds : Unfolds.{u} stock := fun n ind => by
  unfold stock Nat.strongRecOn
  first | exact WellFounded.fix_eq _ _ _ | exact WellFounded.Nat.fix_eq _ _ _

/-- On every version, and on a core with the change. -/
theorem agree {motive : Nat → Sort u} (n : Nat) (ind : ∀ n, (∀ m, m < n → motive m) → motive n) :
    reviewed n ind = stock n ind :=
  unique reviewed stock reviewed_unfolds stock_unfolds n ind

end NatRecursion
