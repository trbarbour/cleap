import KicsLean.SortedModel
import KicsLean.Completeness
theorem CleapLibraryModule.KicsLean.SortedSearch.runtime : True := trivial

/-!
# KicsLean.SortedSearch: the instance theorem over compatible states (step R2, Z11–Z14)

doc/TASK-R2.md, R2.3; doc/DESIGN.md L14, L17, D28; doc/REVIEW-24-36.md §2.

`Completes.has_instance` quantifies over **every** well-scoped map under which a good term
probes to a value. With products that is false: step R1's map aliases a number hole to a pair
hole (X1–X3). This module states the instance theorem over **compatible** states instead (Y6),
and carries compatibility through the search.

* **Z11** `TermTyping`: what a lifted type needs. A type code, typed terms (Y4: holes of the type's
  type code, typed choices, typed guards), typed values, and three facts: the probe of a typed term
  asks the search only for typed choices and compatible extensions; its value is typed; and a
  typed value has a value under every well-typed valuation. Instances: `N.L`, `Bool.L` and
  `Pair.L α β` for any two instances.
* **Z12** `wellTyped_has_instance`: a typed term whose probe under a compatible well-scoped map is
  a value has an instance under the joint model `smodel` (Z9).
* **Z13** `searchAt_compatible`: every map a round of a typed program reports is compatible,
  by search induction (`bfs_answers_inv`). `searchAt_has_instance_wellTyped`: hence every reported
  answer has an instance, where the reported maps are well-scoped.

`Completes` is not changed: the generator connects types to it. Nothing here needs
well-scopedness except the model itself; W3 (reported maps are well-scoped) comes from
`Completes` where there is an instance, and is checked on the run otherwise (Z14).
-/

namespace KicsLean

open DecisionMap

/-! ## Probes, one level -/

theorem Probe.seq2_value {α β γ : Type} {f : α → β → γ} {p : Probe α} {q : Probe β} {v : γ}
    (h : Probe.seq2 f p q = .value v) : ∃ a b, p = .value a ∧ q = .value b ∧ v = f a b := by
  cases p with
  | value a =>
    cases q with
    | value b => simp only [Probe.seq2, Probe.map, Probe.value.injEq] at h; exact ⟨a, b, rfl, rfl, h.symm⟩
    | _ => simp [Probe.seq2, Probe.map] at h
  | _ => simp [Probe.seq2] at h

theorem Probe.map_value {α β : Type} {f : α → β} {p : Probe α} {v : β}
    (h : p.map f = .value v) : ∃ a, p = .value a ∧ v = f a := by
  cases p with
  | value a => simp only [Probe.map, Probe.value.injEq] at h; exact ⟨a, rfl, h.symm⟩
  | _ => simp [Probe.map] at h

/-! ## Z11: well-typed lifted types -/

/-- **Z11.** A lifted type whose typed terms the well-typed instance theorem covers (Y4). -/
class TermTyping (α : Type) (β : outParam Type) [NonDet α] [Normalize α] [Semantics α β] where
  /-- The type code of the type. -/
  typeCode : TypeCode
  /-- Typed terms (Y4). -/
  Typed : TypingCtx → α → Prop
  /-- Typed values: what a probe of a typed term returns. -/
  ValTyped : TypingCtx → α → Prop
  /-- A hole of the type's type code is typed. -/
  hole_typed : ∀ {Γ : TypingCtx} {i : ID}, typeCodeOf Γ i = some typeCode → Typed Γ (NonDet.hole i)
  /-- The probe of a typed term asks only for typed choices and compatible extensions. -/
  probe_ok : ∀ {Γ : TypingCtx} {D : DecisionMap} {t : α}, Compatible Γ D → Typed Γ t →
    ProbeOK Γ (Normalize.probe D t)
  /-- The value of a typed term is typed. -/
  probe_value : ∀ {Γ : TypingCtx} {D : DecisionMap} {t a : α}, Compatible Γ D → Typed Γ t →
    Normalize.probe D t = .value a → ValTyped Γ a
  /-- A typed value has a value under every well-typed valuation. -/
  sem_value : ∀ {Γ : TypingCtx} {σ : Valuation} {a : α}, WellTypedValuation Γ σ → ValTyped Γ a →
    ∃ v, Semantics.sem σ a = .value v
  /-- A ground term of the type's type code decodes. -/
  decode_wellTyped : ∀ {g : GTerm}, matchesTypeCode typeCode g = true → ∃ v, Semantics.decode α g = some v

/-! ### `N.L` -/

/-- Typed `N.L` terms (Y4). -/
inductive N.L.Typed (Γ : TypingCtx) : N.L → Prop
  | zero : N.L.Typed Γ .zero
  | succ {x : N.L} : N.L.Typed Γ x → N.L.Typed Γ (.succ x)
  | choice {i : ID} {ars : List Nat} {alts : Nat → N.L} : ChoiceOK Γ i ars →
      (∀ k, N.L.Typed Γ (alts k)) → N.L.Typed Γ (.choice i ars alts)
  | fail : N.L.Typed Γ .fail
  | hole {i : ID} : typeCodeOf Γ i = some .nat → N.L.Typed Γ (.hole i)
  | guard {g : ID} {c : Constraint} {x : N.L} : ConstraintOK Γ c → N.L.Typed Γ x →
      N.L.Typed Γ (.guard g c x)
  | cut : N.L.Typed Γ .cut

/-- Typed `N.L` values. -/
inductive N.L.ValTyped (Γ : TypingCtx) : N.L → Prop
  | zero : N.L.ValTyped Γ .zero
  | succ {x : N.L} : N.L.ValTyped Γ x → N.L.ValTyped Γ (.succ x)
  | hole {c : ID} : typeCodeOf Γ c = some .nat → N.L.ValTyped Γ (.hole c)

section NL

variable {Γ : TypingCtx} {D : DecisionMap}

theorem N.L.resolve_ok : ∀ (f : Nat) (i : ID), ProbeOK Γ (N.L.resolve D f i)
  | 0, _ => trivial
  | f + 1, i => by
    simp only [N.L.resolve]
    split
    · trivial
    · trivial
    · exact ProbeOK.map (N.L.resolve_ok f _)
    · trivial

theorem N.L.resolve_value (hC : Compatible Γ D) : ∀ (f : Nat) (i : ID) {a : N.L},
    typeCodeOf Γ i = some .nat → N.L.resolve D f i = .value a → N.L.ValTyped Γ a
  | 0, _, _, _, h => by simp [N.L.resolve] at h
  | f + 1, i, a, hs, h => by
    simp only [N.L.resolve] at h
    split at h
    · cases h; exact .hole (by rw [typeCodeOf_canon hC]; exact hs)
    · cases h; exact .zero
    · obtain ⟨a', ha', rfl⟩ := Probe.map_value h
      exact .succ (N.L.resolve_value hC f _ (by simp [ID.child, typeCodeOf_arg, hs, TypeCode.field]) ha')
    · cases h

theorem N.L.probe_ok (hC : Compatible Γ D) {t : N.L} (ht : N.L.Typed Γ t) :
    ProbeOK Γ (N.L.probe D t) := by
  induction ht with
  | zero => trivial
  | succ _ ih => exact ProbeOK.map ih
  | @choice i ars alts hch _ ih =>
    simp only [N.L.probe]
    split
    · exact choiceOK_canon hC hch
    · split
      · exact ih _
      · trivial
  | fail => trivial
  | hole _ => exact N.L.resolve_ok _ _
  | @guard g c x hc _ ih =>
    simp only [N.L.probe]
    split
    · exact ih
    · trivial
    · trivial
    · rename_i j D' h; exact checkConstraint_compatible hC hc h
  | cut => trivial

theorem N.L.probe_value (hC : Compatible Γ D) {t : N.L} (ht : N.L.Typed Γ t) :
    ∀ {a : N.L}, N.L.probe D t = .value a → N.L.ValTyped Γ a := by
  induction ht with
  | zero => intro a h; simp [N.L.probe] at h; subst h; exact .zero
  | succ _ ih =>
    intro a h
    obtain ⟨a', ha', rfl⟩ := Probe.map_value h
    exact .succ (ih ha')
  | choice _ _ ih =>
    intro a h
    simp only [N.L.probe] at h
    split at h
    · cases h
    · split at h
      · exact ih _ h
      · cases h
  | fail => intro a h; simp [N.L.probe] at h
  | hole hs => intro a h; exact N.L.resolve_value hC _ _ hs h
  | guard _ _ ih =>
    intro a h
    simp only [N.L.probe] at h
    split at h
    · exact ih h
    · cases h
    · cases h
    · cases h
  | cut => intro a h; simp [N.L.probe] at h

theorem N.L.sem_valTyped {σ : Valuation} (hσ : WellTypedValuation Γ σ) {a : N.L} (h : N.L.ValTyped Γ a) :
    ∃ v, N.L.sem σ a = .value v := by
  induction h with
  | zero => exact ⟨0, rfl⟩
  | succ _ ih => obtain ⟨v, hv⟩ := ih; exact ⟨v + 1, by simp [N.L.sem, hv, Sem.map]⟩
  | hole hs =>
    obtain ⟨v, hv⟩ := N.L.decode_of_matchesTypeCode (hσ _ _ hs)
    exact ⟨v, by simp [N.L.sem, hv, Sem.ofOption]⟩

end NL

instance : TermTyping N.L Nat where
  typeCode := .nat
  Typed := N.L.Typed
  ValTyped := N.L.ValTyped
  hole_typed h := .hole h
  probe_ok hC ht := N.L.probe_ok hC ht
  probe_value hC ht h := N.L.probe_value hC ht h
  sem_value hσ h := N.L.sem_valTyped hσ h
  decode_wellTyped h := N.L.decode_of_matchesTypeCode h

/-! ### `Bool.L` -/

/-- Typed `Bool.L` terms (Y4). -/
inductive Bool.L.Typed (Γ : TypingCtx) : Bool.L → Prop
  | false : Bool.L.Typed Γ .false
  | true : Bool.L.Typed Γ .true
  | choice {i : ID} {ars : List Nat} {alts : Nat → Bool.L} : ChoiceOK Γ i ars →
      (∀ k, Bool.L.Typed Γ (alts k)) → Bool.L.Typed Γ (.choice i ars alts)
  | fail : Bool.L.Typed Γ .fail
  | hole {i : ID} : typeCodeOf Γ i = some .bool → Bool.L.Typed Γ (.hole i)
  | guard {g : ID} {c : Constraint} {x : Bool.L} : ConstraintOK Γ c → Bool.L.Typed Γ x →
      Bool.L.Typed Γ (.guard g c x)
  | cut : Bool.L.Typed Γ .cut

/-- Typed `Bool.L` values. -/
inductive Bool.L.ValTyped (Γ : TypingCtx) : Bool.L → Prop
  | false : Bool.L.ValTyped Γ .false
  | true : Bool.L.ValTyped Γ .true
  | hole {c : ID} : typeCodeOf Γ c = some .bool → Bool.L.ValTyped Γ (.hole c)

section BL

variable {Γ : TypingCtx} {D : DecisionMap}

theorem Bool.L.probe_ok (hC : Compatible Γ D) {t : Bool.L} (ht : Bool.L.Typed Γ t) :
    ProbeOK Γ (Bool.L.probe D t) := by
  induction ht with
  | false => trivial
  | true => trivial
  | @choice i ars alts hch _ ih =>
    simp only [Bool.L.probe]
    split
    · exact choiceOK_canon hC hch
    · split
      · exact ih _
      · trivial
  | fail => trivial
  | hole _ =>
    simp only [Bool.L.probe, Bool.L.resolve]
    split <;> trivial
  | @guard g c x hc _ ih =>
    simp only [Bool.L.probe]
    split
    · exact ih
    · trivial
    · trivial
    · rename_i j D' h; exact checkConstraint_compatible hC hc h
  | cut => trivial

theorem Bool.L.probe_value (hC : Compatible Γ D) {t : Bool.L} (ht : Bool.L.Typed Γ t) :
    ∀ {a : Bool.L}, Bool.L.probe D t = .value a → Bool.L.ValTyped Γ a := by
  induction ht with
  | false => intro a h; simp [Bool.L.probe] at h; subst h; exact .false
  | true => intro a h; simp [Bool.L.probe] at h; subst h; exact .true
  | choice _ _ ih =>
    intro a h
    simp only [Bool.L.probe] at h
    split at h
    · cases h
    · split at h
      · exact ih _ h
      · cases h
  | fail => intro a h; simp [Bool.L.probe] at h
  | @hole i hs =>
    intro a h
    simp only [Bool.L.probe, Bool.L.resolve] at h
    split at h
    · cases h; exact .hole (by rw [typeCodeOf_canon hC]; exact hs)
    · cases h; exact .false
    · cases h; exact .true
    · cases h
  | guard _ _ ih =>
    intro a h
    simp only [Bool.L.probe] at h
    split at h
    · exact ih h
    · cases h
    · cases h
    · cases h
  | cut => intro a h; simp [Bool.L.probe] at h

theorem Bool.L.sem_valTyped {σ : Valuation} (hσ : WellTypedValuation Γ σ) {a : Bool.L}
    (h : Bool.L.ValTyped Γ a) : ∃ v, Bool.L.sem σ a = .value v := by
  cases h with
  | false => exact ⟨_, rfl⟩
  | true => exact ⟨_, rfl⟩
  | hole hs =>
    obtain ⟨v, hv⟩ := Bool.L.decode_of_matchesTypeCode (hσ _ _ hs)
    exact ⟨v, by simp [Bool.L.sem, hv, Sem.ofOption]⟩

end BL

instance : TermTyping Bool.L Bool where
  typeCode := .bool
  Typed := Bool.L.Typed
  ValTyped := Bool.L.ValTyped
  hole_typed h := .hole h
  probe_ok hC ht := Bool.L.probe_ok hC ht
  probe_value hC ht h := Bool.L.probe_value hC ht h
  sem_value hσ h := Bool.L.sem_valTyped hσ h
  decode_wellTyped h := Bool.L.decode_of_matchesTypeCode h

/-! ### `Pair.L α β` -/

section PairL

variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [TermTyping α α']
  [NonDet β] [Normalize β] [Semantics β β'] [TermTyping β β']

/-- Typed pairs (Y4): components typed by their own instances, holes of the product type code. -/
inductive Pair.L.Typed (Γ : TypingCtx) : Pair.L α β → Prop
  | mk {a : α} {b : β} : TermTyping.Typed Γ a → TermTyping.Typed Γ b →
      Pair.L.Typed Γ (.mk a b)
  | choice {i : ID} {ars : List Nat} {alts : Nat → Pair.L α β} : ChoiceOK Γ i ars →
      (∀ k, Pair.L.Typed Γ (alts k)) → Pair.L.Typed Γ (.choice i ars alts)
  | fail : Pair.L.Typed Γ .fail
  | hole {i : ID} : typeCodeOf Γ i = some (.prod (TermTyping.typeCode α) (TermTyping.typeCode β)) →
      Pair.L.Typed Γ (.hole i)
  | guard {g : ID} {c : Constraint} {x : Pair.L α β} : ConstraintOK Γ c → Pair.L.Typed Γ x →
      Pair.L.Typed Γ (.guard g c x)
  | cut : Pair.L.Typed Γ .cut

/-- Typed pair values. -/
inductive Pair.L.ValTyped (Γ : TypingCtx) : Pair.L α β → Prop
  | mk {a : α} {b : β} : TermTyping.ValTyped Γ a → TermTyping.ValTyped Γ b →
      Pair.L.ValTyped Γ (.mk a b)
  | hole {c : ID} : typeCodeOf Γ c = some (.prod (TermTyping.typeCode α) (TermTyping.typeCode β)) →
      Pair.L.ValTyped Γ (.hole c)

variable {Γ : TypingCtx} {D : DecisionMap}

theorem Pair.L.resolve_ok (hC : Compatible Γ D) {i : ID}
    (hs : typeCodeOf Γ i = some (.prod (TermTyping.typeCode α) (TermTyping.typeCode β))) :
    ProbeOK Γ (Pair.L.resolve (α := α) (β := β) D i) := by
  simp only [Pair.L.resolve]
  split
  · trivial
  · exact ProbeOK.seq2
      (TermTyping.probe_ok hC (TermTyping.hole_typed (by simp [ID.child, typeCodeOf_arg, hs, TypeCode.field])))
      (TermTyping.probe_ok hC (TermTyping.hole_typed (by simp [ID.child, typeCodeOf_arg, hs, TypeCode.field])))
  · trivial

theorem Pair.L.probe_ok (hC : Compatible Γ D) {t : Pair.L α β} (ht : Pair.L.Typed Γ t) :
    ProbeOK Γ (Pair.L.probe D t) := by
  induction ht with
  | mk ha hb => exact ProbeOK.seq2 (TermTyping.probe_ok hC ha) (TermTyping.probe_ok hC hb)
  | @choice i ars alts hch _ ih =>
    simp only [Pair.L.probe]
    split
    · exact choiceOK_canon hC hch
    · split
      · exact ih _
      · trivial
  | fail => trivial
  | hole hs => exact Pair.L.resolve_ok hC hs
  | @guard g c x hc _ ih =>
    simp only [Pair.L.probe]
    split
    · exact ih
    · trivial
    · trivial
    · rename_i j D' h; exact checkConstraint_compatible hC hc h
  | cut => trivial

theorem Pair.L.probe_value (hC : Compatible Γ D) {t : Pair.L α β} (ht : Pair.L.Typed Γ t) :
    ∀ {a : Pair.L α β}, Pair.L.probe D t = .value a → Pair.L.ValTyped Γ a := by
  induction ht with
  | mk ha hb =>
    intro a h
    obtain ⟨a₁, b₁, h₁, h₂, rfl⟩ := Probe.seq2_value h
    exact .mk (TermTyping.probe_value hC ha h₁) (TermTyping.probe_value hC hb h₂)
  | choice _ _ ih =>
    intro a h
    simp only [Pair.L.probe] at h
    split at h
    · cases h
    · split at h
      · exact ih _ h
      · cases h
  | fail => intro a h; simp [Pair.L.probe] at h
  | @hole i hs =>
    intro a h
    simp only [Pair.L.probe, Pair.L.resolve] at h
    split at h
    · cases h; exact .hole (by rw [typeCodeOf_canon hC]; exact hs)
    · obtain ⟨a₁, b₁, h₁, h₂, rfl⟩ := Probe.seq2_value h
      exact .mk
        (TermTyping.probe_value hC
          (TermTyping.hole_typed (by simp [ID.child, typeCodeOf_arg, hs, TypeCode.field])) h₁)
        (TermTyping.probe_value hC
          (TermTyping.hole_typed (by simp [ID.child, typeCodeOf_arg, hs, TypeCode.field])) h₂)
    · cases h
  | guard _ _ ih =>
    intro a h
    simp only [Pair.L.probe] at h
    split at h
    · exact ih h
    · cases h
    · cases h
    · cases h
  | cut => intro a h; simp [Pair.L.probe] at h

theorem Pair.L.decode_wellTyped {g : GTerm}
    (h : matchesTypeCode (.prod (TermTyping.typeCode α) (TermTyping.typeCode β)) g = true) :
    ∃ v, Pair.L.decode (α := α) (β := β) g = some v := by
  match g, h with
  | .app 0 [g₁, g₂], h =>
    simp only [matchesTypeCode, Bool.and_eq_true] at h
    obtain ⟨v₁, hv₁⟩ := TermTyping.decode_wellTyped (α := α) h.1
    obtain ⟨v₂, hv₂⟩ := TermTyping.decode_wellTyped (α := β) h.2
    exact ⟨(v₁, v₂), by simp [Pair.L.decode, hv₁, hv₂]⟩

theorem Pair.L.sem_valTyped {σ : Valuation} (hσ : WellTypedValuation Γ σ) {a : Pair.L α β}
    (h : Pair.L.ValTyped Γ a) : ∃ v, Pair.L.sem σ a = .value v := by
  cases h with
  | mk ha hb =>
    obtain ⟨v₁, hv₁⟩ := TermTyping.sem_value hσ ha
    obtain ⟨v₂, hv₂⟩ := TermTyping.sem_value hσ hb
    exact ⟨(v₁, v₂), by simp [Pair.L.sem, hv₁, hv₂, Sem.seq2, Sem.map]⟩
  | hole hs =>
    obtain ⟨v, hv⟩ := Pair.L.decode_wellTyped (α := α) (β := β) (hσ _ _ hs)
    exact ⟨v, by simp [Pair.L.sem, hv, Sem.ofOption]⟩

end PairL

instance {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [TermTyping α α']
    [NonDet β] [Normalize β] [Semantics β β'] [TermTyping β β'] :
    TermTyping (Pair.L α β) (α' × β') where
  typeCode := .prod (TermTyping.typeCode α) (TermTyping.typeCode β)
  Typed := Pair.L.Typed
  ValTyped := Pair.L.ValTyped
  hole_typed h := .hole h
  probe_ok hC ht := Pair.L.probe_ok hC ht
  probe_value hC ht h := Pair.L.probe_value hC ht h
  sem_value hσ h := Pair.L.sem_valTyped hσ h
  decode_wellTyped h := Pair.L.decode_wellTyped h

/-! ## Z12: the instance theorem over compatible states -/

section Theorems

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [TermTyping α β]

/-- **Z12. S3 over compatible states (D28).** A typed term whose probe under a compatible
well-scoped map is a value has an instance under the joint model `smodel Γ D`, which is coherent
and satisfies the map. -/
theorem wellTyped_has_instance {Γ : TypingCtx} {D : DecisionMap} {t a : α} (hD : D.WellScoped)
    (hC : Compatible Γ D) (ht : TermTyping.Typed Γ t) (h : Normalize.probe D t = .value a) :
    ∃ v, Coherent (smodel Γ D) ∧ (smodel Γ D ⊨ D) ∧ Instance (smodel Γ D) a v := by
  obtain ⟨hc, hs, hσ⟩ := smodel_spec hD hC
  obtain ⟨v, hv⟩ := TermTyping.sem_value hσ (TermTyping.probe_value hC ht h)
  exact ⟨v, hc, hs, hv⟩

/-- **Z13. Compatibility through the search.** Every map a round of a typed program reports is
compatible: the root map is, and the children of a compatible node of a typed term are
(`children_compatible`, `TermTyping.probe_ok`). -/
theorem searchAt_compatible {Γ : TypingCtx} (P : Program α) (n budget : Nat)
    (ht : TermTyping.Typed Γ (P n Supply.root)) :
    ∀ a ∈ (searchAt P n budget).answers, Compatible Γ a.map := by
  intro a ha
  simp only [searchAt, List.mem_reverse] at ha
  exact bfs_answers_inv _ (Compatible Γ)
    (fun D hD => children_compatible hD (TermTyping.probe_ok hD ht)) _ _ _ _
    (by simp [Compatible.nil]) (fun _ h => by simp at h) a ha

/-- **Z13. S3 for typed programs.** Every answer of a round of a typed program whose reported
maps are well-scoped has an instance under the joint model of its map. -/
theorem searchAt_has_instance_wellTyped {Γ : TypingCtx} (P : Program α) (n budget : Nat)
    (ht : TermTyping.Typed Γ (P n Supply.root))
    (hws : ∀ a ∈ (searchAt P n budget).answers, a.map.WellScoped) :
    ∀ a ∈ (searchAt P n budget).answers, ∃ v, Coherent (smodel Γ a.map) ∧
      (smodel Γ a.map ⊨ a.map) ∧ Instance (smodel Γ a.map) a.value v := by
  intro a ha
  have he := searchAt_sound P n budget a ha
  have hp : Normalize.probe a.map (P n Supply.root) = .value a.value := by
    simp only [eval] at he
    cases hq : Normalize.probe a.map (P n Supply.root) <;> rw [hq] at he <;>
      simp_all [Probe.toOutcome]
  exact wellTyped_has_instance (hws a ha) (searchAt_compatible P n budget ht a ha) ht hp

end Theorems

/-- info: 'KicsLean.wellTyped_has_instance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wellTyped_has_instance

/-- info: 'KicsLean.searchAt_compatible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchAt_compatible

/-- info: 'KicsLean.searchAt_has_instance_wellTyped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchAt_has_instance_wellTyped

end KicsLean
