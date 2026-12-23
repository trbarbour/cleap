/-!
# `Nat.strongRecOn` over the recursion that needs no axiom

Lean 4.37.1 defines `Nat.strongRecOn` by the general `WellFounded.fix`, which needs `Classical.choice`. Core also
has `WellFounded.Nat.fix`, recursion along a measure into `Nat`, made by recursion on a counter. The candidate is
that recursion at the identity measure, at the type of the original.
-/

namespace NatRecursion

universe u

/-- The replacement for the body of `Nat.strongRecOn`. -/
@[elab_as_elim] protected def strongRecOn {motive : Nat → Sort u} (n : Nat)
    (ind : ∀ n, (∀ m, m < n → motive m) → motive n) : motive n :=
  WellFounded.Nat.fix (fun n => n) ind n

/-- The replacement for the proof of its equation. -/
protected theorem strongRecOn_eq {motive : Nat → Sort u}
    (ind : ∀ n, (∀ m, m < n → motive m) → motive n) (t : Nat) :
    NatRecursion.strongRecOn t ind = ind t fun m _ => NatRecursion.strongRecOn m ind :=
  WellFounded.Nat.fix_eq (fun n => n) ind t

end NatRecursion
