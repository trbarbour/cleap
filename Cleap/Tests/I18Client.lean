module

public import KicsLean.ExtremalCloser

/-!
# Cleap.Tests.I18Client: a client of the interval closer (step I18, T1)

doc/TASK-I18.md N4, T1. `Linear`, `Solver`, `RefSolver`, `IntervalCloser`, `IntervalRefine` and `ExtremalCloser`
are Lean modules, and so is this file, which imports them without `import all`. The brief separates three questions:

* **Can the client unfold it?** The theorems below use the laws. Then this file asks for what is hidden, and each
  pinned message says that this is the reason of the failure.
* **Does the public file change with the body?** `scripts/module_chain.py` edits the bodies and sees what is built:
  an edit of a hidden one doesn't rebuild this file.
* **Must the client run it?** This one doesn't. `Cleap.Tests.I18Run` does, and is rebuilt when the code changes.
-/

namespace Cleap.Tests.I18Client

open KicsLean KicsLean.Linear

/-! ## By the laws -/

/-- `x ≤ 0` and `1 ≤ x`. -/
def store : List Atom := [.le ⟨[1], 0⟩, .le ⟨[-1], 1⟩]

theorem crossing : Crossing store :=
  ⟨.le ⟨[1], 0⟩, by simp [store], .le ⟨[-1], 1⟩, by simp [store], 0, 1, 0, 1, 1,
    upperB_eq_some_iff.mpr (.inl ⟨single_var 0, rfl, rfl⟩),
    lowerB_eq_some_iff.mpr (.inl ⟨by simpa [Atom.lin] using single_neg_var 0, rfl, rfl⟩), by decide⟩

/-- The solver with the interval closer refutes the store in one call, at every radius. -/
theorem refuted (r f : Nat) (hf : 1 ≤ f) : solve (refSolverC intervalCloser r) f store = [.closed] := by
  obtain ⟨c, hc⟩ := intervalCloser_isSome_of_crossing crossing
  have hk := intervalCloser_checkClose hc
  exact solve_of_close (refSolverC_close_of hc hk r) hk f hf

/-- What either closer proposes refutes the store it was given. -/
theorem sound (Γ : List Atom) (h : intervalCloser Γ ≠ none ∨ extremalCloser Γ ≠ none) (ρ : Nat → Int) :
    ¬ Models ρ Γ := by
  rcases h with h | h
  · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h
    exact checkClose_sound (intervalCloser_checkClose hc) ρ
  · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h
    exact checkClose_sound (extremalCloser_checkClose hc) ρ

/-- A certificate of this file's own, accepted by the checker's law: three times `x ≤ 0` and three times `1 ≤ x`
are worth `3`. -/
theorem own_certificate : checkClose store [(0, 3), (1, 3)] = true :=
  checkClose_iff.mpr ⟨_, 3, .le (p := ⟨[1], 0⟩) rfl (by decide) (.le (p := ⟨[-1], 1⟩) rfl (by decide) .nil),
    by decide, fun ρ => by simp only [Lin.eval, dot]; omega⟩

/-! ## What is hidden -/

/--
error: Type mismatch
  rfl
has type
  ?m.4 = ?m.4
but is expected to have type
  intervalCloser Γ = (intervalCands Γ).head?

Note: The following definitions were not unfolded because their definition is not exposed:
  intervalCloser ↦ 5
  intervalCands ↦ 2
-/
#guard_msgs in
example (Γ : List Atom) : intervalCloser Γ = (intervalCands Γ).head? := rfl

/--
error: Tactic `unfold` failed to unfold `storeWidth` in
  storeWidth Γ = 0
-/
#guard_msgs in
example (Γ : List Atom) : storeWidth Γ = 0 := by unfold storeWidth; rfl

/--
error: Invalid simp theorem `checkClose`: Expected a definition with an exposed body
---
error: `simp` made no progress
-/
#guard_msgs in
example (Γ : List Atom) (c : Comb) : checkClose Γ c = true := by simp only [checkClose]

-- Private helpers of the converted files.
/-- error: Unknown constant `KicsLean.Linear.MulOK.combVal` -/
#guard_msgs in
example := @MulOK.combVal

/-- error: Unknown identifier `xGo_cons` -/
#guard_msgs in
example := @xGo_cons

end Cleap.Tests.I18Client
