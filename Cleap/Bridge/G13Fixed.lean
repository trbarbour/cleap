import Cleap.Bridge.GraphRead
library_module bridge

/-!
# Cleap.Bridge.G13Fixed: a private unknown fixed by a field of the result (step G13.2)

doc/TASK-G13.md Y4, H2. A readable graph says `∃ y, P y`, where `P y` contains the result's equation. At a
given result a field of it that reads `y + k` leaves one candidate for `y`: the field less `k`, or none
when the field is smaller than `k`. These are the laws; `Cleap.Bridge.G13Solve` finds the field, and
checks the rest of `P` at the candidate.

A field of a given result is read by `fstV`, `sndV` and `numV?`, which compute. A result with an undefined
part has a field that is no number (`numV? = none`), and then no `y` gives it.
-/

namespace Cleap.Bridge.Fixed

open Cleap.Source

universe u

/-- **The existential over a fixed unknown** is the predicate at its one candidate. -/
theorem exists_fixed {α : Sort u} {P : α → Prop} (u : α) (h : ∀ y, P y → y = u) : (∃ y, P y) ↔ P u :=
  ⟨fun ⟨y, hy⟩ => h y hy ▸ hy, fun h => ⟨_, h⟩⟩

/-- A field `n` that is the `k`-fold successor of `y` fixes `y`. -/
theorem fix_add {n y k : Nat} (h : n = y + k) : y = n - k := (Nat.sub_eq_of_eq_add h).symm

/-- A field that is the `k`-fold successor of a number is at least `k`. -/
theorem le_of_add {n y k : Nat} (h : n = y + k) : k ≤ n := h ▸ Nat.le_add_left k y

/-- **H2**: an unknown that a field `n` reads as its `k`-fold successor is `n - k`, and there is none when
`n < k`. -/
theorem exists_fixed_add {P : Nat → Prop} (n k : Nat) (h : ∀ y, P y → n = y + k) :
    (∃ y, P y) ↔ k ≤ n ∧ P (n - k) := by
  rw [exists_fixed (n - k) fun y hy => fix_add (h y hy)]
  exact ⟨fun hp => ⟨h _ hp ▸ Nat.le_add_left k _, hp⟩, And.right⟩

/-- H2 where the field is smaller than `k`: nothing. -/
theorem not_exists_fixed_add {P : Nat → Prop} {n k : Nat} (h : ∀ y, P y → n = y + k) (hk : n < k) :
    ¬ ∃ y, P y := fun ⟨y, hy⟩ => absurd (le_of_add (h y hy)) (Nat.not_le_of_lt hk)

/-- The first field of a pair value. -/
def fstV {a b : Ty} : Val (.pair a b) → Val a
  | .pair x _ => x
  | .bot => .bot

/-- The second field of a pair value. -/
def sndV {a b : Ty} : Val (.pair a b) → Val b
  | .pair _ y => y
  | .bot => .bot

/-- The number a value is, or `none` for a value that is none: an undefined one, a bit, a pair. -/
def numV? : {a : Ty} → Val a → Option Nat
  | _, .nzero => some 0
  | _, .succ x => (numV? x).map (· + 1)
  | _, .bot | _, .zero | _, .one | _, .pair .. => none

theorem numV?_ofNat : (n : Nat) → numV? (Val.ofNat n) = some n
  | 0 => rfl
  | n + 1 => by simp only [Val.ofNat, numV?, numV?_ofNat n, Option.map_some]

/-- A field that a total number equals is that number. -/
theorem num_of_eq {x : Val .nat} {t n : Nat} (h : x = Val.ofNat t) (hx : numV? x = some n) : n = t :=
  Option.some.inj (hx.symm.trans (h ▸ numV?_ofNat t))

/-- An undefined field equals no number. -/
theorem no_num {x : Val .nat} {t : Nat} (h : x = Val.ofNat t) (hx : numV? x = none) : False :=
  Option.noConfusion (hx.symm.trans (h ▸ numV?_ofNat t))

end Cleap.Bridge.Fixed
