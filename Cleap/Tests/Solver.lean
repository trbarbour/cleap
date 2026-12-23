import KicsLean.Solver

/-!
# Cleap.Tests.Solver: checked constraint steps (step C1, C1.1–C1.3)

doc/TASK-C1.md, T0–T8; `KicsLean/Linear.lean` (model relation and checkers) and
`KicsLean/Solver.lean` (checked driver, projection, entailed-atom removal).

Variables are indices: `x` is 0 and `y` is 1. Every number below was found by `#eval` and is
pinned by `decide` or `rfl`.
-/

namespace Cleap.Tests.Solver

open KicsLean.Linear

/-! ## The running store -/

/-- `x = y + 1`, written `x - y - 1 = 0`. -/
def xEq : Atom := .eq ⟨[1, -1], -1⟩
/-- `y ≥ 0`, written `-y ≤ 0`. -/
def yNonneg : Atom := .le ⟨[0, -1], 0⟩
/-- `x ≥ 1`, written `1 - x ≤ 0`. -/
def xGe1 : Atom := .le ⟨[-1], 1⟩
/-- `x ≤ 0`. -/
def xLe0 : Atom := .le ⟨[1], 0⟩
/-- `x ≤ 1`, written `x - 1 ≤ 0`: false in models of `{x ≥ 1}` with `x = 5`. -/
def xLe1 : Atom := .le ⟨[1], -1⟩

/-! ## T1: the derivation law, with an example -/

/-- From `x = y + 1` and `y ≥ 0`, the certificate `-1 · (x - y - 1) + 1 · (-y)` derives `x ≥ 1`. -/
theorem t1_accepts : checkDerive [xEq, yNonneg] xGe1 [(0, -1), (1, 1)] = true := by decide

theorem t1_derives (ρ : Nat → Int) (h : Models ρ [xEq, yNonneg]) : 1 ≤ ρ 0 := by
  have := checkDerive_sound t1_accepts h
  simp only [xGe1, Atom.holds, Lin.eval, dot] at this
  omega

/-! ## T2: the closure law -/

theorem t2_accepts : checkClose [xGe1, xLe0] [(0, 1), (1, 1)] = true := by decide

theorem t2_closed (ρ : Nat → Int) : ¬ Models ρ [xGe1, xLe0] := checkClose_sound t2_accepts ρ

/-! ## T3: the split law -/

/-- Splitting `x` at 0 gives `x ≤ 0` and `1 - x ≤ 0`. -/
theorem t3_shape : splitAtoms 0 0 = (.le ⟨[1], 0⟩, .le ⟨[-1], 1⟩) := by decide

theorem t3_cover (ρ : Nat → Int) : ρ 0 ≤ 0 ∨ 1 ≤ ρ 0 := by
  have := split_sound 0 0 ρ
  simp only [t3_shape, Atom.holds, Lin.eval, dot] at this
  omega

/-! ## T4: the model law -/

theorem t4_accepts : checkModel [xEq, yNonneg] [1, 0] = true := by decide

theorem t4_model : Models (envOf [1, 0]) [xEq, yNonneg] := checkModel_sound t4_accepts

/-! ## T5: false certificates are rejected -/

/-- `{x ≥ 1}` has models, so no closure is accepted; here two candidates. -/
theorem t5_bogus_close : checkClose [xGe1] [(0, 1)] = false ∧ checkClose [xGe1] [(0, -1)] = false := by
  decide

/-- `x = 0, y = 0` is not a model of `x = y + 1`. -/
theorem t5_bogus_model : checkModel [xEq] [0, 0] = false := by decide

/-- A negative multiplier on an inequality is rejected. -/
theorem t5_negative : checkDerive [xGe1] xLe1 [(0, -1)] = false := by decide

/-- The mutant combination without the sign test. -/
def combineMut (Γ : List Atom) : Comb → Option Lin
  | [] => some ⟨[], 0⟩
  | (i, m) :: c =>
    match Γ[i]?, combineMut Γ c with
    | some a, some q => some ((a.lin.scale m).add q)
    | _, _ => none

/-- The mutant derivation checker (inequalities only). -/
def checkDeriveMut (Γ : List Atom) (a : Atom) (c : Comb) : Bool :=
  match combineMut Γ c with
  | none => false
  | some q => let r := a.lin.sub q; r.isConst && decide (r.const ≤ 0)

theorem t5_mutant_accepts : checkDeriveMut [xGe1] xLe1 [(0, -1)] = true := by decide

/-- The mutant derives a false atom: `x = 5` models `{x ≥ 1}` but not `x ≤ 1`. So the sign test
is what makes the derivation law hold. -/
theorem t5_mutant_unsound :
    ∃ Γ a c ρ, checkDeriveMut Γ a c = true ∧ Models ρ Γ ∧ ¬ a.holds ρ := by
  refine ⟨[xGe1], xLe1, [(0, -1)], fun _ => 5, t5_mutant_accepts, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    show Lin.eval (fun _ => 5) ⟨[-1], 1⟩ ≤ 0
    decide
  · show ¬ (Lin.eval (fun _ => 5) ⟨[1], -1⟩ ≤ 0)
    decide

/-! ## T6: the checked driver -/

/-- An untrusted solver that always claims "closed", with a made-up certificate. -/
def liar : List Atom → Verdict := fun _ => .close [(0, 1)]

/-- Against a store with models, the liar yields only unresolved leaves. -/
theorem t6_liar : (solve liar 3 [xGe1]).all Leaf.isUnresolved = true := by decide

/-- Fuel 0 and `unknown` give an unresolved leaf. -/
theorem t6_fuel0 (s : List Atom → Verdict) (Γ : List Atom) : solve s 0 Γ = [.unresolved Γ] := rfl
theorem t6_unknown (Γ : List Atom) : solve (fun _ => .unknown) 4 Γ = [.unresolved Γ] := rfl

/-- A small test solver: split `x` at 0 on a one-atom store; otherwise propose the model
`x = 1` or a closure certificate. -/
def splitter : List Atom → Verdict := fun Γ =>
  match Γ.length with
  | 1 => .split 0 0
  | _ => if checkModel Γ [1] then .model [1] else .close [(0, 1), (1, -1)]

/-- `{x = 1}`: the branch `x ≤ 0` is closed, the branch `x ≥ 1` has the checked model `x = 1`. -/
theorem t6_splitter : solve splitter 3 [.eq ⟨[1], -1⟩] =
    [.closed, .model [1] [.le ⟨[-1], 1⟩, .eq ⟨[1], -1⟩]] := by decide

/-- The test solver closes the T2 store. -/
theorem t6_closes : solve (fun _ => .close [(0, 1), (1, 1)]) 1 [xGe1, xLe0] = [.closed] := by decide

/-- The test solver confirms the T4 model. -/
theorem t6_models : solve (fun _ => .model [1, 0]) 1 [xEq, yNonneg] =
    [.model [1, 0] [xEq, yNonneg]] := by decide

/-- K5 for the splitter: `x = 1` is the only model of `{x = 1}`. -/
theorem t6_k5 (ρ : Nat → Int) : Models ρ [.eq ⟨[1], -1⟩] ↔
    ∃ l ∈ solve splitter 3 [.eq ⟨[1], -1⟩], ∃ Δ, l.store = some Δ ∧ Models ρ Δ :=
  solve_models_iff splitter ρ 3 _

/-! ## TASK-C1b T8: one work account across a split (W8, B1) -/

/-- A solver that splits forever on `x`, which only adds redundant atoms. -/
def forever : List Atom → Verdict := fun _ => .split 0 0

/-- The driver of step C1, kept here as a test-only copy: each child of a split gets the remaining
fuel, so the leaves can number `2 ^ fuel`. -/
def solveOld (solver : List Atom → Verdict) : Nat → List Atom → List Leaf
  | 0, Γ => [.unresolved Γ]
  | f + 1, Γ =>
    match solver Γ with
    | .derive a c => if checkDerive Γ a c then solveOld solver f (a :: Γ) else [.unresolved Γ]
    | .split x c => solveOld solver f ((splitAtoms x c).1 :: Γ) ++ solveOld solver f ((splitAtoms x c).2 :: Γ)
    | .close c => if checkClose Γ c then [.closed] else [.unresolved Γ]
    | .model m => if checkModel Γ m then [.model m Γ] else [.unresolved Γ]
    | .unknown => [.unresolved Γ]

/-- **T8.** At budget 10 the shared account gives 11 leaves and spends the whole budget, so at most
10 solver calls; the old per-branch fuel gives `2 ^ 10` leaves. -/
theorem t8_account :
    (solve forever 10 [xGe1]).length = 11 ∧ (solveW forever 10 10 [xGe1]).2 = 0 ∧
    (solveOld forever 10 [xGe1]).length = 1024 := by
  decide +kernel

/-- **B1**, for every solver: at most `f + 1` leaves. -/
example (s : List Atom → Verdict) (Γ : List Atom) : (solve s 10 Γ).length ≤ 11 :=
  solve_leaves_le s 10 Γ

/-! ## T7: projection -/

/-- Projecting `y` out of `{x = y + 1, y ≥ 0}` substitutes `y = x - 1` into `y ≥ 0`. -/
theorem t7_shape : project 1 [xEq, yNonneg] = some [.le ⟨[-1, 0], 1⟩] := by decide

/-- **T7.** `∃ y, x = y + 1 ∧ y ≥ 0` holds exactly when `1 ≤ x`. -/
theorem t7_law (ρ : Nat → Int) : (∃ v, Models (update ρ 1 v) [xEq, yNonneg]) ↔ 1 ≤ ρ 0 := by
  rw [project_iff t7_shape]
  rw [Models.singleton]
  simp only [Atom.holds, Lin.eval, dot]
  -- `omega` on an `↔` goal uses `Classical.choice`; one direction at a time does not.
  exact ⟨fun h => by omega, fun h => by omega⟩

/-- The mutant projection: drop every atom that mentions `y`. -/
def projectMut (y : Nat) (Γ : List Atom) : List Atom := Γ.filter fun a => coeffAt a.lin y == 0

theorem t7_mutant_shape : projectMut 1 [xEq, yNonneg] = [] := by decide

/-- The mutant fails the law: with `x = 0`, no `y` works, but the mutant's store is empty. -/
theorem t7_mutant_fails :
    ¬ ∀ ρ, (∃ v, Models (update ρ 1 v) [xEq, yNonneg]) ↔ Models ρ (projectMut 1 [xEq, yNonneg]) := by
  intro h
  have h0 := (h fun _ => 0).mpr (by rw [t7_mutant_shape]; exact Models.nil _)
  rw [t7_law] at h0
  exact absurd h0 (by decide)

/-- `x = 2y` has no unit coefficient on `y`: no projection, and the store keeps `y` (Q8). -/
theorem t7_none : project 1 [.eq ⟨[1, -2], 0⟩] = none := by decide

/-! ## T8: entailed-atom removal -/

/-- With the T1 certificate (indices into the rest), `x ≥ 1` is removed. -/
theorem t8_drops : dropEntailed [(0, -1), (1, 1)] [xGe1, xEq, yNonneg] = [xEq, yNonneg] := by decide

theorem t8_law (ρ : Nat → Int) :
    Models ρ [xEq, yNonneg] ↔ Models ρ [xGe1, xEq, yNonneg] := by
  rw [← t8_drops]; exact dropEntailed_iff _ _ ρ

/-- A wrong certificate leaves the store as it is. -/
theorem t8_keeps : dropEntailed [(0, 1)] [xGe1, xEq, yNonneg] = [xGe1, xEq, yNonneg] := by decide

/-- Removal without the precondition changes the models: the T7 mutant drops atoms that the
rest does not derive. -/
theorem t8_unchecked :
    Models (fun _ => 0) (projectMut 1 [xEq, yNonneg]) ∧ ¬ Models (fun _ => 0) [xEq, yNonneg] := by
  refine ⟨by rw [t7_mutant_shape]; exact Models.nil _, ?_⟩
  intro h
  have := h xEq List.mem_cons_self
  revert this; decide

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.Solver.t1_derives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t1_derives
/-- info: 'Cleap.Tests.Solver.t5_mutant_unsound' depends on axioms: [propext] -/
#guard_msgs in #print axioms t5_mutant_unsound
/-- info: 'Cleap.Tests.Solver.t6_k5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t6_k5
/-- info: 'Cleap.Tests.Solver.t7_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t7_law
/-- info: 'Cleap.Tests.Solver.t7_mutant_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t7_mutant_fails
/-- info: 'Cleap.Tests.Solver.t8_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t8_law

/-! ## The group's axioms (pinned)

Moved from the two files themselves: `#print axioms` is refused in a file with a `module` header (step I15.3). -/

/-- info: 'KicsLean.Linear.checkDerive_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms checkDerive_sound

/-- info: 'KicsLean.Linear.checkClose_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms checkClose_sound

/-- info: 'KicsLean.Linear.checkDerive' does not depend on any axioms -/
#guard_msgs in #print axioms checkDerive

/-- info: 'KicsLean.Linear.solve_models_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms solve_models_iff
/-- info: 'KicsLean.Linear.solve_leaves_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms solve_leaves_le

/-- info: 'KicsLean.Linear.project_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms project_iff

/-- info: 'KicsLean.Linear.dropEntailed_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dropEntailed_iff

/-- info: 'KicsLean.Linear.solve' does not depend on any axioms -/
#guard_msgs in #print axioms solve

end Cleap.Tests.Solver
