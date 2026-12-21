import Cleap.Std.ProdProj
import Cleap.Std.ProdBranch
library_module generator

/-!
# Cleap.Std.ProdProjSem: what a pair hole and its projections mean (step P11)

doc/TASK-P11.md M3; Fable's rulings 1 and 2b on P11. The joint meaning of a pair hole `i` is the
decoding of its term `σ i`, a pair constructor whose arguments decode as the fields. Under a coherent
valuation those arguments are what `σ` gives the fields' IDs `.arg 0 i` and `.arg 1 i`, so the
projection of the hole (`Prod.L.fstP`, the hole at `.arg 0 i`) means the first field of what the
pair hole means: one valuation reads the pair and its opened fields (M3).

Stated for holes, the only pair a projection is applied to in a lifted program (the lift maps a
projection of a variable, and a pair variable bound by `free` is a hole); generic in the field
types, with no query in sight. These are the two library facts that the joint source theorem of a
query with a constrained free pair needs (Fable's ruling 2b, item 4; REPORT-V9 P5).
-/

namespace Cleap.Std.ProdProjSem

open KicsLean

variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [Simulates α α']
  [TermTyping α α'] [BranchTerm α α'] [NonDet β] [Normalize β] [Semantics β β']
  [Simulates β β'] [TermTyping β β'] [BranchTerm β β']

omit [NonDet β] [Normalize β] [Semantics β β'] [Simulates β β'] [TermTyping β β'] [BranchTerm β β'] in
/-- A field hole means the decoding of its term, under the joint meaning too. -/
theorem field_hole_semA (σ : Valuation) (i : ID) :
    BranchTerm.semA σ (NonDet.hole i : α) = .ofOption (Semantics.decode (α := α) (σ i)) := by
  rw [BranchTerm.noAtom_semA σ (BranchTerm.noAtom_hole i), Simulates.sem_hole]

/-- **The joint meaning of a pair hole**: a value exactly when its term is the pair constructor
with arguments that decode as the two fields. -/
theorem hole_semA_iff (σ : Valuation) (i : ID) (v : α' × β') :
    BranchTerm.semA σ (NonDet.hole i : Prod.L α β) = .value v ↔
      ∃ g₁ g₂, σ i = .app 0 [g₁, g₂] ∧ Semantics.decode (α := α) g₁ = some v.1 ∧
        Semantics.decode (α := β) g₂ = some v.2 := by
  show Sem.ofOption (Cleap.Std.ProdJoint.decodePair α β (σ i)) = .value v ↔ _
  constructor
  · intro h
    match hs : σ i, h with
    | .app 0 [g₁, g₂], h =>
      simp only [Cleap.Std.ProdJoint.decodePair] at h
      cases h₁ : Semantics.decode (α := α) g₁ with
      | none => simp [h₁, Sem.ofOption] at h
      | some a =>
        cases h₂ : Semantics.decode (α := β) g₂ with
        | none => simp [h₁, h₂, Sem.ofOption] at h
        | some b =>
          simp only [h₁, h₂, Sem.ofOption, Sem.value.injEq] at h
          subst h
          exact ⟨g₁, g₂, rfl, h₁, h₂⟩
    | .app 0 [], h => simp [Cleap.Std.ProdJoint.decodePair, Sem.ofOption] at h
    | .app 0 [_], h => simp [Cleap.Std.ProdJoint.decodePair, Sem.ofOption] at h
    | .app 0 (_ :: _ :: _ :: _), h => simp [Cleap.Std.ProdJoint.decodePair, Sem.ofOption] at h
    | .app (_ + 1) _, h => simp [Cleap.Std.ProdJoint.decodePair, Sem.ofOption] at h
  · rintro ⟨g₁, g₂, hs, h₁, h₂⟩
    simp only [Cleap.Std.ProdJoint.decodePair, hs, h₁, h₂, Sem.ofOption]

/-- **M3: the pair hole and its fields under one valuation.** Under a coherent valuation, where a
pair hole means `v`, the field holes at `.arg 0 i` and `.arg 1 i` mean `v.1` and `v.2`. -/
theorem hole_fields {σ : Valuation} (hc : Coherent σ) {i : ID} {v : α' × β'}
    (h : BranchTerm.semA σ (NonDet.hole i : Prod.L α β) = .value v) :
    BranchTerm.semA σ (NonDet.hole (.arg 0 i) : α) = .value v.1 ∧
      BranchTerm.semA σ (NonDet.hole (.arg 1 i) : β) = .value v.2 := by
  obtain ⟨g₁, g₂, hs, h₁, h₂⟩ := (hole_semA_iff σ i v).mp h
  have e₀ : σ (.arg 0 i) = g₁ := by
    have := hc i 0 (by rw [hs]; exact Nat.zero_lt_two)
    simp only [hs] at this
    exact this.symm
  have e₁ : σ (.arg 1 i) = g₂ := by
    have := hc i 1 (by rw [hs]; exact Nat.one_lt_two)
    simp only [hs] at this
    exact this.symm
  rw [field_hole_semA, field_hole_semA, e₀, e₁, h₁, h₂]
  exact ⟨rfl, rfl⟩

/-- **The meaning of the first projection** (Fable's ruling 1), at every coherent valuation: the
projection of a pair hole means the first field of what the hole means. -/
theorem fstP_hole_semA {σ : Valuation} (hc : Coherent σ) {i : ID} {v : α' × β'}
    (h : BranchTerm.semA σ (NonDet.hole i : Prod.L α β) = .value v) :
    BranchTerm.semA σ (Prod.L.fstP (NonDet.hole i : Prod.L α β)) = .value v.1 := by
  rw [Prod.L.fstP_hole]; exact (hole_fields hc h).1

/-- **The meaning of the second projection**, at every coherent valuation. -/
theorem sndP_hole_semA {σ : Valuation} (hc : Coherent σ) {i : ID} {v : α' × β'}
    (h : BranchTerm.semA σ (NonDet.hole i : Prod.L α β) = .value v) :
    BranchTerm.semA σ (Prod.L.sndP (NonDet.hole i : Prod.L α β)) = .value v.2 := by
  rw [Prod.L.sndP_hole]; exact (hole_fields hc h).2

/-! ## The realisation law (step V11, K1; doc/TASK-V11.md J1)

One root realises the pair: under a coherent valuation in which the root holds a ground term of a
product type code, the pair hole means `v` **exactly when** its two field holes mean `v.1` and
`v.2`. The reverse direction takes the parent's constructor from the root's typing, and each
child's term from coherence; two independently decoded children would not supply it. The law is
compositional: `hole_real_typed` types the children, so it applies again at a field that is itself
a pair (the nested example in `Cleap.Bridge.V11Tests`). -/

/-- A ground term of a product type code is the pair constructor. -/
theorem prod_shape {s t : TypeCode} {g : GTerm} (ht : matchesTypeCode (.prod s t) g = true) :
    ∃ g₁ g₂, g = .app 0 [g₁, g₂] ∧ matchesTypeCode s g₁ = true ∧ matchesTypeCode t g₂ = true := by
  match g, ht with
  | .app 0 [g₁, g₂], ht =>
    simp only [matchesTypeCode, Bool.and_eq_true] at ht
    exact ⟨g₁, g₂, rfl, ht.1, ht.2⟩

/-- Under a coherent valuation, the children of a pair root are its fields' IDs. -/
theorem children_eq {σ : Valuation} (hc : Coherent σ) {i : ID} {g₁ g₂ : GTerm}
    (hs : σ i = .app 0 [g₁, g₂]) : σ (.arg 0 i) = g₁ ∧ σ (.arg 1 i) = g₂ := by
  have e₀ := hc i 0 (by rw [hs]; exact Nat.zero_lt_two)
  have e₁ := hc i 1 (by rw [hs]; exact Nat.one_lt_two)
  simp only [hs] at e₀ e₁
  exact ⟨e₀.symm, e₁.symm⟩

/-- **The children of a typed pair root are typed** (what carries K1 into a nested pair). -/
theorem hole_real_typed {σ : Valuation} (hc : Coherent σ) {i : ID} {s t : TypeCode}
    (ht : matchesTypeCode (.prod s t) (σ i) = true) :
    matchesTypeCode s (σ (.arg 0 i)) = true ∧ matchesTypeCode t (σ (.arg 1 i)) = true := by
  obtain ⟨g₁, g₂, hs, h₁, h₂⟩ := prod_shape ht
  obtain ⟨e₀, e₁⟩ := children_eq hc hs
  rw [e₀, e₁]; exact ⟨h₁, h₂⟩

/-- **K1, the realisation law.** -/
theorem hole_real {σ : Valuation} (hc : Coherent σ) {i : ID} {s t : TypeCode}
    (ht : matchesTypeCode (.prod s t) (σ i) = true) (v : α' × β') :
    BranchTerm.semA σ (NonDet.hole i : Prod.L α β) = .value v ↔
      BranchTerm.semA σ (NonDet.hole (.arg 0 i) : α) = .value v.1 ∧
        BranchTerm.semA σ (NonDet.hole (.arg 1 i) : β) = .value v.2 := by
  refine ⟨hole_fields hc, fun ⟨h₁, h₂⟩ => ?_⟩
  obtain ⟨g₁, g₂, hs, -, -⟩ := prod_shape ht
  obtain ⟨e₀, e₁⟩ := children_eq hc hs
  rw [field_hole_semA, e₀] at h₁
  rw [field_hole_semA, e₁] at h₂
  refine (hole_semA_iff σ i v).mpr ⟨g₁, g₂, hs, ?_, ?_⟩
  · cases hd : Semantics.decode (α := α) g₁ with
    | none => rw [hd] at h₁; cases h₁
    | some x => rw [hd] at h₁; cases h₁; rfl
  · cases hd : Semantics.decode (α := β) g₂ with
    | none => rw [hd] at h₂; cases h₂
    | some x => rw [hd] at h₂; cases h₂; rfl

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Std.ProdProjSem.hole_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hole_fields
/-- info: 'Cleap.Std.ProdProjSem.hole_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hole_real

end Cleap.Std.ProdProjSem
