import NatFixtures.Clients

/-!
# A client that looks into the operator

Its proof unfolds `Nat.strongRecOn` and uses the equation of what is inside. So the proof made over the release isn't
a proof once the body is another one: the kernel refuses it, and that must be seen. Compiled again over a core with
the change, the same source gives a proof. These are two results.
-/

namespace NatFixtures

/-- The statement and the proof both mention the operator. The equation is proved with whatever
the operator is made of. -/
theorem countdown_succ (n : Nat) : (countdown (n + 1)).1 = n :: (countdown n).1 := by
  have h : ∀ n, countdown n = step n fun m _ => countdown m := fun n => by
    unfold countdown Nat.strongRecOn
    first | exact WellFounded.fix_eq _ _ _ | exact WellFounded.Nat.fix_eq _ _ _
  rw [h]; rfl

end NatFixtures
