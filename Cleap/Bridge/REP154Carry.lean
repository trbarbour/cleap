import Cleap.Bridge.REP132Settle

/-!
# Cleap.Bridge.REP154Carry: equations for whole weights hold for fractions too (step REP154)

Brief REP154 of the work packages after #1314 (#1379); doc/DESIGN.md D24, D33, Q22. One side of a choice may weigh `x/m`
and the other one `y/m`. Core `Rat` uses the axiom of choice, so all counts here are whole numbers: a weighted sum of
fractions is multiplied by `m ^ N`, where `N` is at least the depth of the tree (`fsum`).

The equations of steps REP122 and REP132 hold for all whole weights. They need no second proof for fractions. For each
number `T` take the number `p = m * T + 1`. There are whole weights `X` with `m * X = x` up to multiples of
`p`. So the equation for `X`, multiplied by a power of `m`, is the one for `x/m` up to multiples of `p`. Two numbers
that agree up to multiples of `p` for arbitrarily large `p` are equal.

* `Frac`, `whole`: the two weights with their denominator, and the whole weights that stand for them.
* `fsum`, `fsize`: a weighted sum, multiplied by a power of the denominator.
* `Near`: equal up to multiples of `p`. **`near_sum`**: the sum with the weights `whole` is near the one with fractions.
* **`carry`**: so an equation for whole weights is one for fractions.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

/-- The weights `x/m` and `y/m` for the two sides of a choice. -/
structure Frac where
  x : Nat
  y : Nat
  m : Nat
  deriving DecidableEq, Repr

namespace Frac

/-- No part of it is zero. -/
def Pos (q : Frac) : Prop := 1 ≤ q.x ∧ 1 ≤ q.y ∧ 1 ≤ q.m
instance (q : Frac) : Decidable q.Pos := inferInstanceAs (Decidable (_ ∧ _))

/-- What is left of the numbers is near the fractions up to multiples of this one. -/
def base (q : Frac) (T : Nat) : Nat := q.m * T + 1

/-- Whole weights that stand for the fractions. -/
def whole (q : Frac) (T : Nat) : Wt := sides (q.x * (1 + T * (q.m - 1))) (q.y * (1 + T * (q.m - 1)))

theorem whole_counts {q : Frac} (h : q.Pos) (T : Nat) : Counts (q.whole T) := fun _ b => by
  have i : ∀ {a : Nat}, 1 ≤ a → 1 ≤ a * (1 + T * (q.m - 1)) := fun i => Nat.mul_le_mul i (Nat.le_add_right 1 _)
  cases b
  · exact i h.1
  · exact i h.2.1

end Frac

/-! ## Sums of fractions -/

section Sums

variable {β : Type} {q : Frac}

/-- How many choices there are on the longest way. -/
def depth : Tr β → Nat
  | .leaf _ => 0
  | .node _ l r => max (depth l) (depth r) + 1

/-- **The sum over the leaves**, each with the product of the fractions on its way, times `m ^ N`. This is right if `N`
is at least the depth of the tree. -/
def fsum (q : Frac) (f : β → Nat) : Nat → Tr β → Nat
  | N, .leaf y => q.m ^ N * f y
  | N, .node _ l r => q.x * fsum q f (N - 1) l + q.y * fsum q f (N - 1) r

/-- The weight of all leaves, times `m ^ N`. -/
def fsize (q : Frac) (N : Nat) (t : Tr β) : Nat := fsum q (fun _ => 1) N t

theorem fsum_le {f g : β → Nat} (h : ∀ y, f y ≤ g y) : ∀ (N : Nat) (t : Tr β), fsum q f N t ≤ fsum q g N t
  | _, .leaf y => Nat.mul_le_mul_left _ (h y)
  | _, .node _ l r => Nat.add_le_add (Nat.mul_le_mul_left _ (fsum_le h _ l)) (Nat.mul_le_mul_left _ (fsum_le h _ r))

/-- A sum with something in it isn't zero. -/
theorem fsum_pos {f : β → Nat} (h : q.Pos) : ∀ (N : Nat) {t : Tr β}, 1 ≤ t.sum f → 1 ≤ fsum q f N t
  | _, .leaf _, i => Nat.mul_le_mul (Nat.pow_pos h.2.2) i
  | N, .node _ l r, i => by
    show 1 ≤ q.x * _ + q.y * _
    by_cases j : 1 ≤ l.sum f
    · exact Nat.le_trans (Nat.mul_le_mul h.1 (fsum_pos h (N - 1) j)) (Nat.le_add_right ..)
    · have i : 1 ≤ l.sum f + r.sum f := i
      exact Nat.le_trans (Nat.mul_le_mul h.2.1 (fsum_pos h (N - 1) (t := r) (by omega))) (Nat.le_add_left ..)

end Sums

/-! ## Equal up to multiples -/

/-- `a` is `h`, but for a multiple of `p`. -/
def Near (p a h : Nat) : Prop := ∃ j, a = h + p * j

theorem Near.rfl {p a : Nat} : Near p a a := ⟨0, _root_.rfl⟩

theorem Near.add {p a b h k : Nat} : Near p a h → Near p b k → Near p (a + b) (h + k)
  | ⟨i, e⟩, ⟨j, e'⟩ => ⟨i + j, by rw [e, e', Nat.mul_add]; exact Nat.add_add_add_comm ..⟩

theorem Near.mul {p a b h k : Nat} : Near p a h → Near p b k → Near p (a * b) (h * k)
  | ⟨i, e⟩, ⟨j, e'⟩ => ⟨h * j + i * (k + p * j), by
    rw [e, e', Nat.add_mul, Nat.mul_add h, Nat.mul_assoc p i, Nat.mul_left_comm h p j, Nat.mul_add p, Nat.add_assoc]⟩

/-- **Two numbers that are near the same ones for arbitrarily large `p` are equal.** -/
theorem near_eq {m h k : Nat} (i : 1 ≤ m) (n : ∀ T, ∃ a, Near (m * T + 1) a h ∧ Near (m * T + 1) a k) : h = k := by
  obtain ⟨a, ⟨u, e⟩, ⟨v, e'⟩⟩ := n (h + k)
  have big : h + k ≤ m * (h + k) := Nat.le_mul_of_pos_left _ i
  have e := congrArg (· % (m * (h + k) + 1)) (e.symm.trans e')
  simp only [Nat.add_mul_mod_self_left] at e
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e

/-- The whole weight that stands for `x/m`. -/
theorem near_side {x m : Nat} (i : 1 ≤ m) (T : Nat) : Near (m * T + 1) (m * (x * (1 + T * (m - 1)))) x := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨x * n, ?_⟩
  rw [Nat.add_sub_cancel]
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm, Nat.mul_left_comm]
  omega

/-- **The sum with whole weights, times a power of `m`, is near the one with fractions.** -/
theorem near_sum {β : Type} {q : Frac} (i : 1 ≤ q.m) (T : Nat) (f : β → Nat) : ∀ {N : Nat} {t : Tr β}, depth t ≤ N →
    Near (q.base T) (q.m ^ N * wsum (q.whole T) f t) (fsum q f N t)
  | _, .leaf _, _ => .rfl
  | 0, .node _ _ _, h => absurd h (Nat.not_succ_le_zero _)
  | N + 1, .node p l r, h => by
    have h := Nat.le_of_succ_le_succ h
    have a := (near_side (x := q.x) i T).mul (near_sum i T f (Nat.le_trans (Nat.le_max_left ..) h))
    have b := (near_side (x := q.y) i T).mul (near_sum i T f (Nat.le_trans (Nat.le_max_right ..) h))
    have e : q.m ^ (N + 1) * wsum (q.whole T) f (.node p l r) =
        q.m * (q.x * (1 + T * (q.m - 1))) * (q.m ^ N * wsum (q.whole T) f l) +
          q.m * (q.y * (1 + T * (q.m - 1))) * (q.m ^ N * wsum (q.whole T) f r) := by
      show _ * (_ * _ + _ * _) = _
      rw [Nat.mul_add, Nat.pow_succ, Nat.mul_comm (q.m ^ N) q.m, Nat.mul_mul_mul_comm q.m (q.m ^ N),
        Nat.mul_mul_mul_comm q.m (q.m ^ N)]
      rfl
    rw [e]
    exact a.add b

/-- A product of two counts, each with its own power of `m`. -/
theorem Near.both {p m N n a b h k : Nat} (c : Near p (m ^ N * a) h) (d : Near p (m ^ n * b) k) :
    Near p (m ^ (N + n) * (a * b)) (h * k) := by
  rw [Nat.pow_add, Nat.mul_mul_mul_comm]
  exact c.mul d

theorem Near.plus {p m a b h k : Nat} (c : Near p (m * a) h) (d : Near p (m * b) k) : Near p (m * (a + b)) (h + k) := by
  rw [Nat.mul_add]
  exact c.add d

/-- **An equation for all whole weights holds for fractions.** -/
theorem carry {q : Frac} (i : 1 ≤ q.m) {n h k : Nat} (e : ∀ T, ∃ a, Near (q.base T) (q.m ^ n * a) h ∧
    Near (q.base T) (q.m ^ n * a) k) : h = k :=
  near_eq i fun T => (e T).imp' (q.m ^ n * ·) fun _ => id

end Cleap.Trace.Obs.FieldsEnv.Nine
