import Cleap.Std.ProdJoint
library_module generator

/-!
# Cleap.Std.ProdModel: the common model of a pair (step P4.2)

doc/TASK-P4.md B4, Q2–Q4. `Completes.has_instance` asks for a valuation to be **constructed**: one
coherent `σ ⊨ D` under which the probe's value has an instance. For a pair, the two fields'
instances must come from that one `σ`, so two existence proofs, one per field, don't combine
(REVIEW-B3-K3-P3-S5 F6).

The stronger field lemma Q2 asks for exists already, in step R2's typed path: a typed value
has a value under **every** well-typed valuation (`TermTyping.sem_value`). So the common model
is specified, not found: `smodel Γ D` (Z9), the map's decisions completed by the witness of
each undecided class's type code (Q3: a fresh pair hole gets `app 0 [_, _]`, never the nullary
default of `DecisionMap.model`; a repeated scalar hole reads one class, so one value).

* `ValTY`: the typed values of a pair (the rules of the reference `Pair.L.ValTyped`).
* `probe_ok`: the probe of a typed pair keeps the map compatible (Z13's premise), so a search
  from a compatible root reports only compatible maps.
* `probe_value`: the value of a typed pair (`Prod.L.TY`, the owner's table) under a compatible
  map is typed.
* `sem_value`: a typed pair value has a meaning (`ProdJoint.sem`) under every well-typed
  valuation.
* **B4** `common_model`: a typed pair whose probe under a compatible well-scoped map is a value
  has a joint instance under `smodel Γ D`, which is coherent, satisfies the map and is
  well-typed; for a constructor value, both fields have an instance under it
  (`common_model_mk`).

**What B4 needed** (Q4): a typing context `Γ`, `Compatible Γ D`, and the typed term
(`Prod.L.TY Γ t`). Goodness was not used. It could not replace them: the hazard of P4.0 appears
after an alias between a number root and a pair root, under a well-scoped map, from a term that
every goodness accepts (`Cleap.Tests.ProdP4`, E1).
-/

namespace Cleap.Std.ProdModel

open KicsLean DecisionMap Cleap.Std.ProdJoint

variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [TermTyping α α']
  [NonDet β] [Normalize β] [Semantics β β'] [TermTyping β β']

/-- The type code of a pair of the two field types. -/
abbrev pairCode (α β : Type) {α' β' : Type} [NonDet α] [Normalize α] [Semantics α α']
    [TermTyping α α'] [NonDet β] [Normalize β] [Semantics β β'] [TermTyping β β'] : TypeCode :=
  .prod (TermTyping.typeCode α) (TermTyping.typeCode β)

/-- Typed pair values: typed fields, or a hole of the pair's type code. -/
inductive ValTY (Γ : TypingCtx) : Prod.L α β → Prop
  | mk {a : α} {b : β} : TermTyping.ValTyped Γ a → TermTyping.ValTyped Γ b → ValTY Γ (.mk a b)
  | hole {c : ID} : typeCodeOf Γ c = some (pairCode α β) → ValTY Γ (.hole c)

variable {Γ : TypingCtx} {D : DecisionMap}

/-- The field holes of a pair hole have the field type codes (the probe reads `i.child t`, not the
child of `i`'s canonical ID). -/
theorem typeCodeOf_field0 {i : ID} (hs : typeCodeOf Γ i = some (pairCode α β)) :
    typeCodeOf Γ (i.child 0) = some (TermTyping.typeCode α) := by
  simp [ID.child, typeCodeOf_arg, hs, TypeCode.field]

theorem typeCodeOf_field1 {i : ID} (hs : typeCodeOf Γ i = some (pairCode α β)) :
    typeCodeOf Γ (i.child 1) = some (TermTyping.typeCode β) := by
  simp [ID.child, typeCodeOf_arg, hs, TypeCode.field]

/-- The probe of a typed pair asks only for typed choices and compatible extensions, so the
children of a compatible node are compatible (`children_compatible`, Z13). -/
theorem probe_ok (hC : Compatible Γ D) {t : Prod.L α β} (ht : Prod.L.TY Γ t) :
    ProbeOK Γ (Prod.L.probe D t) := by
  induction ht with
  | mk ha hb =>
    simp only [Prod.L.probe]
    exact ProbeOK.seq2 (ProbeOK.seq2 (p := .value _) trivial (TermTyping.probe_ok hC ha))
      (TermTyping.probe_ok hC hb)
  | @choice i ars alts hch _ ih =>
    simp only [Prod.L.probe]
    split
    · exact choiceOK_canon hC hch
    · split
      · exact ih _
      · trivial
  | fail => trivial
  | @hole i hs =>
    simp only [Prod.L.probe, Prod.L.resolve]
    split
    · exact ProbeOK.seq2 (ProbeOK.seq2 (p := .value _) trivial
        (TermTyping.probe_ok hC (TermTyping.hole_typed (typeCodeOf_field0 hs))))
        (TermTyping.probe_ok hC (TermTyping.hole_typed (typeCodeOf_field1 hs)))
    · trivial
    · trivial
  | @guard g c x hc _ ih =>
    simp only [Prod.L.probe]
    split
    · exact ih
    · trivial
    · rename_i j D' h; exact checkConstraint_compatible hC hc h
    · trivial
  | cut => trivial

/-- The value of a typed pair under a compatible map is typed. -/
theorem probe_value (hC : Compatible Γ D) {t : Prod.L α β} (ht : Prod.L.TY Γ t) :
    ∀ {a : Prod.L α β}, Prod.L.probe D t = .value a → ValTY Γ a := by
  induction ht with
  | mk ha hb =>
    intro a h
    simp only [Prod.L.probe] at h
    obtain ⟨f, b₁, hf, h₂, rfl⟩ := Probe.seq2_value h
    obtain ⟨a₁, h₁, rfl⟩ := Probe.map_value hf
    exact .mk (TermTyping.probe_value hC ha h₁) (TermTyping.probe_value hC hb h₂)
  | choice _ _ ih =>
    intro a h
    simp only [Prod.L.probe] at h
    split at h
    · cases h
    · split at h
      · exact ih _ h
      · cases h
  | fail => intro a h; simp [Prod.L.probe] at h
  | @hole i hs =>
    intro a h
    simp only [Prod.L.probe, Prod.L.resolve] at h
    split at h
    · obtain ⟨f, b₁, hf, h₂, rfl⟩ := Probe.seq2_value h
      obtain ⟨a₁, h₁, rfl⟩ := Probe.map_value hf
      exact .mk
        (TermTyping.probe_value hC (TermTyping.hole_typed (typeCodeOf_field0 hs)) h₁)
        (TermTyping.probe_value hC (TermTyping.hole_typed (typeCodeOf_field1 hs)) h₂)
    · cases h; exact .hole (by rw [typeCodeOf_canon hC]; exact hs)
    · cases h
  | guard _ _ ih =>
    intro a h
    simp only [Prod.L.probe] at h
    split at h
    · exact ih h
    · cases h
    · cases h
    · cases h
  | cut => intro a h; simp [Prod.L.probe] at h

/-- A ground term of the pair's type code decodes as a pair. -/
theorem decodePair_wellTyped {g : GTerm} (h : matchesTypeCode (pairCode α β) g = true) :
    ∃ p, decodePair α β g = some p := by
  match g, h with
  | .app 0 [g₁, g₂], h =>
    simp only [matchesTypeCode, Bool.and_eq_true] at h
    obtain ⟨v₁, hv₁⟩ := TermTyping.decode_wellTyped (α := α) h.1
    obtain ⟨v₂, hv₂⟩ := TermTyping.decode_wellTyped (α := β) h.2
    exact ⟨(v₁, v₂), by simp [decodePair, hv₁, hv₂]⟩

/-- **Q2, the field lemma, for a pair.** A typed pair value has a meaning under every well-typed
valuation, so under any one specified well-typed completion of the map. -/
theorem sem_value {σ : Valuation} (hσ : WellTypedValuation Γ σ) {a : Prod.L α β}
    (h : ValTY Γ a) : ∃ p, sem σ a = .value p := by
  cases h with
  | mk ha hb =>
    obtain ⟨v₁, hv₁⟩ := TermTyping.sem_value hσ ha
    obtain ⟨v₂, hv₂⟩ := TermTyping.sem_value hσ hb
    exact ⟨(v₁, v₂), by simp [sem, hv₁, hv₂, Sem.seq2, Sem.map]⟩
  | hole hs =>
    obtain ⟨p, hp⟩ := decodePair_wellTyped (α := α) (β := β) (hσ _ _ hs)
    exact ⟨p, by simp [sem, hp, Sem.ofOption]⟩

/-- **B4, the common model.** A typed pair whose probe under a compatible well-scoped map is a
value has a joint instance under the one valuation `smodel Γ D`, which is coherent, satisfies
the map and is well-typed. -/
theorem common_model (hD : D.WellScoped) (hC : Compatible Γ D) {t a : Prod.L α β}
    (ht : Prod.L.TY Γ t) (h : Prod.L.probe D t = .value a) :
    Coherent (smodel Γ D) ∧ (smodel Γ D ⊨ D) ∧ WellTypedValuation Γ (smodel Γ D) ∧
      ∃ p, JointInstance (smodel Γ D) a p := by
  obtain ⟨hc, hs, hσ⟩ := smodel_spec hD hC
  exact ⟨hc, hs, hσ, sem_value hσ (probe_value hC ht h)⟩

/-- **B4, both fields.** When the value is a constructor, its two fields have an instance under
the same `smodel Γ D` (`joint_instance`). -/
theorem common_model_mk (hD : D.WellScoped) (hC : Compatible Γ D) {t : Prod.L α β} {a : α}
    {b : β} (ht : Prod.L.TY Γ t) (h : Prod.L.probe D t = .value (.mk a b)) :
    ∃ u v, Instance (smodel Γ D) a u ∧ Instance (smodel Γ D) b v := by
  obtain ⟨_, _, _, ⟨u, v⟩, hp⟩ := common_model hD hC ht h
  exact ⟨u, v, (joint_instance _ a b u v).1 hp⟩

end Cleap.Std.ProdModel

/-! ## Axiom pins -/

/-- info: 'Cleap.Std.ProdModel.probe_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdModel.probe_ok
/-- info: 'Cleap.Std.ProdModel.probe_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdModel.probe_value
/-- info: 'Cleap.Std.ProdModel.common_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdModel.common_model
/-- info: 'Cleap.Std.ProdModel.common_model_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdModel.common_model_mk
