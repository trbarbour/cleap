/-!
# The equation determines the operator

Two operators that satisfy the equation of strong recursion agree at every point, for a dependent motive too. The
proof is by structural induction on a bound, so it uses neither operator under review, nor any other recursion of
core's. What it uses is `funext`, so `Quot.sound`.

This is an equality in the logic. It says nothing of what the kernel computes: a client may still need the old
operator to unfold. `NatFixtures.lean` has clients of both kinds.
-/

namespace NatRecursion

universe u

/-- `op` satisfies the equation of strong recursion on `Nat`. -/
def Unfolds (op : {motive : Nat → Sort u} → (n : Nat) → (∀ n, (∀ m, m < n → motive m) → motive n) → motive n) : Prop :=
  ∀ {motive : Nat → Sort u} (n : Nat) (ind : ∀ n, (∀ m, m < n → motive m) → motive n),
    op n ind = ind n fun m _ => op m ind

theorem unique_below {motive : Nat → Sort u} (ind : ∀ n, (∀ m, m < n → motive m) → motive n)
    (f g : ∀ n, motive n) (hf : ∀ n, f n = ind n fun m _ => f m) (hg : ∀ n, g n = ind n fun m _ => g m) :
    ∀ k n, n < k → f n = g n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, n, h =>
    (hf n).trans <| (congrArg (ind n) <| funext fun m => funext fun hm =>
      unique_below ind f g hf hg k m (Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ h))).trans (hg n).symm

/-- **The interface determines the result.** -/
theorem unique (op op' : {motive : Nat → Sort u} → (n : Nat) → (∀ n, (∀ m, m < n → motive m) → motive n) → motive n)
    (h : Unfolds op) (h' : Unfolds op') {motive : Nat → Sort u} (n : Nat)
    (ind : ∀ n, (∀ m, m < n → motive m) → motive n) : op n ind = op' n ind :=
  unique_below ind (fun n => op n ind) (fun n => op' n ind) (fun n => h n ind) (fun n => h' n ind) (n + 1) n
    (Nat.lt_succ_self n)

end NatRecursion
