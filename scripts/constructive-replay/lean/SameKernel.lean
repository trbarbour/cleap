/-!
# What the restricted kernel justifies by itself

Compiled by the *source* version, Lean 4.38, and checked by it.

**Recursion over `<` on `Nat` needs no choice**, and core has the operator already: `WellFounded.Nat.fix`,
which recurses on a counter. Core's `Nat.strongRecOn` goes through the general `WellFounded.fix` instead, and
in the arithmetic fixtures it is the only declaration that does. `verify.py` puts the body below in its
place, and nothing else, and has Lean 4.38 check the result.

**The general operator is another matter.** `search` shows what any realisation of it would give without an
axiom: a program that finds a solution from the bare truth that there is one. That isn't a proof that no
realisation exists. See `REPORT-I17C.md`.
-/

namespace SameKernel

universe u v

/-- For `Nat.strongRecOn`, with its type. -/
noncomputable def strongRecOn {motive : Nat → Sort u} (n : Nat)
    (ind : (n : Nat) → ((m : Nat) → m < n → motive m) → motive n) : motive n :=
  WellFounded.Nat.fix (fun n => n) ind n

/-- The equation that determines it. -/
theorem strongRecOn_eq {motive : Nat → Sort u} (n : Nat)
    (ind : (n : Nat) → ((m : Nat) → m < n → motive m) → motive n) :
    strongRecOn n ind = ind n fun m _ => strongRecOn m ind :=
  WellFounded.Nat.fix_eq (fun n => n) ind n

/-- The general operator, with its equation, as something that one might be given. -/
structure Operator where
  fixF : ∀ {α : Sort u} {r : α → α → Prop} {C : α → Sort v},
    ((x : α) → ((y : α) → r y x → C y) → C x) → (x : α) → Acc r x → C x
  eq : ∀ {α : Sort u} {r : α → α → Prop} {C : α → Sort v} (F : (x : α) → ((y : α) → r y x → C y) → C x)
    (x : α) (a : Acc r x), fixF F x a = F x fun y p => fixF F y (a.inv p)

/-- `n + 1` comes before `n` as long as `p n` fails, so the search from `n` ends if there is a solution. -/
def Before (p : Nat → Bool) (m n : Nat) : Prop := m = n + 1 ∧ p n = false

theorem before_acc (p : Nat → Bool) (k : Nat) (hk : p k = true) : ∀ d n, n + d = k → Acc (Before p) n
  | 0, _, h => ⟨_, fun _ hm => Bool.noConfusion (hk.symm.trans ((congrArg p h).symm.trans hm.2))⟩
  | d + 1, n, h => ⟨_, fun _ hm => hm.1 ▸ before_acc p k hk d (n + 1) (Nat.succ_add_eq_add_succ n d ▸ h)⟩

/-- **Unbounded search.** The truth of `∃ n, p n` holds no number, and gives no bound. -/
def search (I : Operator.{1, 1}) (p : Nat → Bool) (h : ∃ n, p n = true) : { n // p n = true } :=
  I.fixF (r := Before p) (C := fun _ => { n // p n = true })
    (fun n ih => match hp : p n with
      | true => ⟨n, hp⟩
      | false => ih (n + 1) ⟨rfl, hp⟩)
    0 (h.elim fun k hk => before_acc p k hk k 0 (Nat.zero_add k))

end SameKernel
