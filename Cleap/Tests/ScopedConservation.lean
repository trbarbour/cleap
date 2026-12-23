import KicsLean.ScopedRepair
import Cleap.Tests.ScopedProducts

/-!
# Cleap.Tests.ScopedConservation: the product repair on the P1.0 examples (steps P1.1, P1.2)

doc/TASK-P1.md X2–X4, C1–C3.

* **X2 on the witnesses.** The witnesses of C1, C2 and C3 are well-typed (`wellTyped_ofRootsT`,
  no `FlatCtx`).
* **X4 on bindings.** C1's ill-typed raw witness, repaired, keeps its bindings and the arbitrary
  value of the shared field. C3's raw witness, repaired, still satisfies its scoped bindings; X1's raw
  witness, repaired, does not satisfy its unscoped ones (the scope premise is needed).
* **Liveness.** `live_lost` again, with the library repair.
* **X4 on a program.** A number read from the second field of a pair root: the program is typed
  and scoped, the context is not flat, and the well-typed and raw relations agree
  (`answers_iff_raw_scoped`); `7` is an answer of both.
-/

namespace Cleap.Tests.ScopedConservation

open KicsLean Cleap.Tests.ScopedProducts

/-- The data roots of `Γ`. -/
theorem Γ_data {pth : Path} {s : TypeCode} (h : Γ pth = some (.data s)) :
    (pth = [0] ∨ pth = [1]) ∧ s = .prod .nat .nat ∨ pth = [2] ∧ s = .nat := by
  unfold Γ at h
  by_cases h01 : pth = [0] ∨ pth = [1]
  · rw [ite_eq_left h01] at h; cases h; exact .inl ⟨h01, rfl⟩
  · rw [ite_eq_right h01] at h
    by_cases h2 : pth = [2]
    · rw [ite_eq_left h2] at h; cases h; exact .inr ⟨h2, rfl⟩
    · rw [ite_eq_right h2] at h; cases h

theorem Γ_not_flat : ¬ FlatCtx Γ := fun h => h [0] .nat .nat (by decide)

/-! ## X2 on the witnesses -/

theorem c1_wellTyped : WellTypedValuation Γ τ₁ := by
  apply wellTyped_ofRootsT
  intro pth s h
  rcases Γ_data h with ⟨h01, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ite_eq_left h01]; rfl
  · rfl

theorem c2c_wellTyped : WellTypedValuation Γ τc := by
  apply wellTyped_ofRootsT
  intro pth s h
  rcases Γ_data h with ⟨h01, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ite_eq_left h01]; rfl
  · rfl

theorem c3_wellTyped : WellTypedValuation Γ τ₃ := by
  apply wellTyped_ofRootsT
  intro pth s h
  rcases Γ_data h with ⟨h01, rfl⟩ | ⟨rfl, rfl⟩
  · have h2 : pth ≠ [2] := by rcases h01 with rfl | rfl <;> decide
    rw [ite_eq_right h2, ite_eq_left h01]; rfl
  · rfl

/-! ## X4 on bindings -/

theorem c3_scoped : BindsScoped [] D₃ := by
  simp [BindsScoped, D₃, InScope, z]

theorem c3_bindOK : ∀ b ∈ D₃, BindOK Γ b := by
  intro b hb
  simp only [D₃, List.mem_singleton] at hb
  subst hb
  exact ⟨[.nat], rfl, rfl⟩

/-- C3 by X4: the repair of the raw witness satisfies the scoped bindings and is well-typed. -/
theorem c3_repaired : satB (repairT Γ σ₃) D₃ = true ∧ WellTypedValuation Γ (repairT Γ σ₃) :=
  ⟨satB_repairT (Valuation.ofRoots_coherent _) (LiveScope.nil _ _) c3_scoped c3_bindOK c3_raw_sat,
    wellTypedValuation_repairT Γ σ₃⟩

/-- C1's bindings are typed. -/
theorem c1_bindOK : ∀ b ∈ D₁, BindOK Γ b := by
  intro b hb
  simp only [D₁, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact ⟨[.nat, .nat], rfl, rfl⟩
  · exact ⟨[.nat, .nat], rfl, rfl⟩
  · exact ⟨.prod .nat .nat, rfl, rfl⟩
  · exact ⟨[.nat], rfl, rfl⟩

/-- An ill-typed raw witness of C1: the shared first field is `5`, the second fields and the
number root are malformed. -/
def σ₁ : Valuation := Valuation.ofRoots fun pth =>
  if pth = [0] ∨ pth = [1] then .app 0 [num 5, .app 7 [.app 0 []]] else .app 3 []

theorem c1_raw_sat : satB σ₁ D₁ = true := by decide

theorem c1_raw_not_typed : ¬ WellTypedValuation Γ σ₁ := fun h =>
  absurd (h z .nat (by decide)) (by decide)

/-- **C1 by X4**: the repair of the ill-typed witness keeps the bindings, with the shared field's
value (`5`, arbitrary) kept, and is well-typed. -/
theorem c1_repaired : satB (repairT Γ σ₁) D₁ = true ∧ repairT Γ σ₁ (.arg 0 p) = num 5 ∧
    WellTypedValuation Γ (repairT Γ σ₁) :=
  ⟨satB_repairT (Valuation.ofRoots_coherent _) (LiveScope.nil _ _) c1_scoped c1_bindOK c1_raw_sat,
    by decide, wellTypedValuation_repairT Γ σ₁⟩

/-- X1 without scope: the repair of the raw witness loses the bindings (as every well-typed
valuation must, `x1_no_typed`). -/
theorem x1_repaired_unsat : satB (repairT Γ σ) D = false :=
  x1_no_typed _ (coherent_repairT Γ σ) (wellTypedValuation_repairT Γ σ)

/-! ## Liveness -/

theorem live_lost_repairT : repairT Γ σL (.arg 0 p) ≠ repairT Γ σL z := by decide

/-! ## X4 on a program -/

/-- Open `p` as a pair; read its second field. -/
def second : Program N.L := fun _ _ => .choice p [2] fun _ => .hole (.arg 1 p)

theorem second_typedScoped (n : Nat) : TypedScoped (β := Nat) Γ (second n Supply.root) where
  typed := .choice (fun k a h => by
      match k, h with
      | 0, h => cases h; exact ⟨[.nat, .nat], rfl, rfl⟩)
    (fun _ => .hole rfl)
  inScope := .choice trivial fun k a h => by
    match k, h with
    | 0, h => cases h; exact .hole ⟨trivial, 2, List.mem_singleton_self _, by decide⟩

/-- **X4.** The well-typed and raw relations agree on `second`, in a context with products. -/
theorem second_iff_raw (v : Nat) : answers Γ second v ↔ answersRaw second v :=
  answers_iff_raw_scoped second_typedScoped v

/-- A raw answer, from the valuation that makes `p` the pair `(0, 7)`. -/
theorem second_raw7 : answersRaw second 7 :=
  ⟨0, Valuation.ofRoots fun pth => if pth = [0] then .app 0 [num 0, num 7] else .app 0 [],
    Valuation.ofRoots_coherent _, by decide⟩

theorem second_answers7 : answers Γ second 7 := (second_iff_raw 7).mpr second_raw7

/-! ## Axiom pins -/

/-- info: 'Cleap.Tests.ScopedConservation.Γ_not_flat' does not depend on any axioms -/
#guard_msgs in #print axioms Γ_not_flat
/-- info: 'Cleap.Tests.ScopedConservation.c1_wellTyped' depends on axioms: [propext] -/
#guard_msgs in #print axioms c1_wellTyped
/-- info: 'Cleap.Tests.ScopedConservation.c2c_wellTyped' depends on axioms: [propext] -/
#guard_msgs in #print axioms c2c_wellTyped
/-- info: 'Cleap.Tests.ScopedConservation.c3_wellTyped' depends on axioms: [propext] -/
#guard_msgs in #print axioms c3_wellTyped
/-- info: 'Cleap.Tests.ScopedConservation.c3_repaired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms c3_repaired
/-- info: 'Cleap.Tests.ScopedConservation.x1_repaired_unsat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms x1_repaired_unsat
/-- info: 'Cleap.Tests.ScopedConservation.live_lost_repairT' does not depend on any axioms -/
#guard_msgs in #print axioms live_lost_repairT
/-- info: 'Cleap.Tests.ScopedConservation.second_typedScoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms second_typedScoped
/-- info: 'Cleap.Tests.ScopedConservation.second_iff_raw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms second_iff_raw
/-- info: 'Cleap.Tests.ScopedConservation.second_raw7' depends on axioms: [propext] -/
#guard_msgs in #print axioms second_raw7
/-- info: 'Cleap.Tests.ScopedConservation.second_answers7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms second_answers7
/-- info: 'Cleap.Tests.ScopedConservation.c1_bindOK' depends on axioms: [propext] -/
#guard_msgs in #print axioms c1_bindOK
/-- info: 'Cleap.Tests.ScopedConservation.c1_raw_sat' does not depend on any axioms -/
#guard_msgs in #print axioms c1_raw_sat
/-- info: 'Cleap.Tests.ScopedConservation.c1_raw_not_typed' does not depend on any axioms -/
#guard_msgs in #print axioms c1_raw_not_typed
/-- info: 'Cleap.Tests.ScopedConservation.c1_repaired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms c1_repaired

end Cleap.Tests.ScopedConservation
