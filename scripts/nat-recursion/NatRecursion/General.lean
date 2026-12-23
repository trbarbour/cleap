/-!
# What the general operator would give, from its type alone

`scripts/constructive-replay/lean/SameKernel.lean` derives an unbounded search from the general recursion operator
together with its equation. The equation isn't used. Here the operator is only an inhabitant of its type, so
weakening the computation law of a proposed operator doesn't remove the obstacle: what comes out carries its own
proof that it is a solution.

This is no proof that the operator has no realisation. It says what a realisation would do.
-/

namespace NatRecursion.General

universe u v

set_option linter.checkUnivs false in
/-- The type of `WellFounded.fixF`, and nothing about what an inhabitant computes. -/
abbrev OperatorType := ∀ {α : Sort u} {r : α → α → Prop} {C : α → Sort v},
  ((x : α) → ((y : α) → r y x → C y) → C x) → (x : α) → Acc r x → C x

/-- `n + 1` comes before `n` as long as `p n` fails, so the search from `n` ends if there is a solution. -/
def Before (p : Nat → Bool) (m n : Nat) : Prop := m = n + 1 ∧ p n = false

theorem before_acc (p : Nat → Bool) (k : Nat) (hk : p k = true) : ∀ d n, n + d = k → Acc (Before p) n
  | 0, _, h => ⟨_, fun _ hm => Bool.noConfusion (hk.symm.trans ((congrArg p h).symm.trans hm.2))⟩
  | d + 1, n, h => ⟨_, fun _ hm => hm.1 ▸ before_acc p k hk d (n + 1) (Nat.succ_add_eq_add_succ n d ▸ h)⟩

/-- **Unbounded search from any inhabitant.** The truth of `∃ n, p n` holds no number, and gives no bound. -/
def search (fixF : OperatorType.{1, 1}) (p : Nat → Bool) (h : ∃ n, p n = true) : { n // p n = true } :=
  fixF (r := Before p) (C := fun _ => { n // p n = true })
    (fun n ih => match hp : p n with
      | true => ⟨n, hp⟩
      | false => ih (n + 1) ⟨rfl, hp⟩)
    0 (h.elim fun k hk => before_acc p k hk k 0 (Nat.zero_add k))

end NatRecursion.General
