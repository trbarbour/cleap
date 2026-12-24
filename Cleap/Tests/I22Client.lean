module

public import KicsLean.Equality

/-!
# Cleap.Tests.I22Client: a client of `Lifted`, `Meaning` and `Equality` (step I22, T4)

doc/TASK-I22.md N3, N4, T4. The three files are Lean modules, and so is this one, which imports them without `import all`.
For each it proves something by the laws alone, then asks for a hidden body, and the pinned message says that this is the
reason of the failure. `scripts/module_chain.py` checks that an edit of a hidden body doesn't build this file again.
-/

namespace Cleap.Tests.I22Client

open KicsLean

variable {σ : Valuation}

/-! ## `KicsLean.Lifted`: the hand-written lifts -/

/-- `1 + y` is `succ y` at every fuel. -/
theorem add_one (n : Nat) (y : N.L) : add.L n (.succ .zero) y = .succ y := by
  cases n with
  | zero => rw [add.L_zero, add.G_succ, add.G_zero]
  | succ n => rw [add.L_succ, add.G_succ, add.G_zero]

/-- A guard on the argument stays in front of the result (`Passes`). -/
theorem not_guard (n : Nat) (g : ID) (c : Constraint) (x : Bool.L) :
    not.L (n + 1) (NonDet.guard g c x) = NonDet.guard g c (not.L (n + 1) x) := by
  rw [not.L_succ]; exact (not.G_passes _).guard g c x

/--
error: Type mismatch
  rfl
has type
  ?m.3 = ?m.3
but is expected to have type
  double.L n x = add.L n x x

Note: The following definitions were not unfolded because their definition is not exposed:
  double.L ↦ 3
  add.L ↦ 3
-/
#guard_msgs in
example (n : Nat) (x : N.L) : double.L n x = add.L n x x := rfl

/-! ## `KicsLean.Meaning`: by unfolding `sem`, then by the laws -/

/-- `sem` is exposed, and `map_value` says how `Sem.map` goes on. -/
theorem sem_two : N.L.sem σ (.succ (.succ .zero)) = .value 2 := by
  simp only [N.L.sem, Sem.map_value]

/-- A binding that the valuation doesn't satisfy makes the term fail. -/
theorem guard_fails (g i j : ID) (h : σ i ≠ σ j) (x : N.L) :
    N.L.sem σ (.guard g (.bind [(i, .alias j)]) x) = .fail := by
  simp only [N.L.sem, Constraint.gate_bind]
  exact ite_eq_right fun e => h (Decision.holds_alias_iff.mp (Constraint.holds_bind_iff.mp e (i, .alias j) (.head _)))

/-- The predicates are exposed: a proof of `Coherent` is a function. -/
theorem coherent_child (h : Coherent σ) (i : ID) (ht : 0 < (σ i).arity) : (σ i).args[0] = σ (.arg 0 i) := h i 0 ht

/--
error: Type mismatch
  rfl
has type
  ?m.5 = ?m.5
but is expected to have type
  Decision.holds σ i (Decision.alias j) = (σ i == σ j)

Note: The following definitions were not unfolded because their definition is not exposed:
  GTerm.decEq ↦ 3
  Decision.holds ↦ 8
-/
#guard_msgs in
example (i j : ID) : (Decision.alias j).holds σ i = (σ i == σ j) := rfl

/--
error: Type mismatch
  rfl
has type
  ?m.13 = ?m.13
but is expected to have type
  Sem.map f (Sem.value 1) = Sem.value (f 1)

Note: The following definitions were not unfolded because their definition is not exposed:
  Sem.map ↦ 3
-/
#guard_msgs in
example (f : Nat → Nat) : (Sem.value 1).map f = .value (f 1) := rfl

/-! ## `KicsLean.Equality`: `=:=` by its theorems -/

/-- `1 =:= 2` has no solution, under any coherent valuation, whatever the unifier's code is. -/
theorem one_ne_two (hσ : Coherent σ) (s : Supply) :
    Bool.L.sem σ (unify s (N.L.succ .zero) (N.L.succ (.succ .zero))) = .fail :=
  (N.L.unify_sem hσ s _ _ (x := 1) (y := 2) (by simp only [N.L.sem, Sem.map_value]) sem_two).trans
    (ite_eq_right (by decide))

/-- A number is equal to itself: exactly when it has a value. -/
theorem self_eq (hσ : Coherent σ) (s : Supply) (a : N.L) :
    Bool.L.sem σ (unify s a a) = .value true ↔ ∃ x, N.L.gsem σ a = .value x := by
  rw [N.L.unify_true_iff hσ]; exact exists_congr fun _ => and_self_iff

/--
error: Type mismatch
  rfl
has type
  ?m.5 = ?m.5
but is expected to have type
  (Sem.value v).isValue = true

Note: The following definitions were not unfolded because their definition is not exposed:
  Sem.isValue ↦ 3
-/
#guard_msgs in
example (v : Nat) : (Sem.value v).isValue = true := rfl

/--
error: Tactic `unfold` failed to unfold `unify` in
  unify s N.L.zero N.L.zero = Bool.L.true
-/
#guard_msgs in
example (s : Supply) : unify s N.L.zero N.L.zero = Bool.L.true := by unfold unify; rfl

-- A private helper of the converted file.
/-- error: Unknown constant `KicsLean.N.L.unify_outcome` -/
#guard_msgs in
example := @N.L.unify_outcome

end Cleap.Tests.I22Client
