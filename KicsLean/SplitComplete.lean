import KicsLean.Products
import KicsLean.SortedSearch
import KicsLean.Answers
theorem CleapLibraryModule.KicsLean.SplitComplete.runtime : True := trivial

/-!
# KicsLean.SplitComplete: the split interface of a complete search (step P5.1, Q24)

doc/TASK-P5.md W1–W4, G2; doc/DESIGN.md Q24, D28, D39; doc/reports/REPORT-P4.md F2, F3, F6.

`Completes` asks two things of a type: one step of the search along a valuation (`simulate`), and
an instance of every value under every well-scoped map (`has_instance`). Step P4 showed that the
second is false for a good, typed pair: a well-scoped map can alias a number root to a pair root.
So the interface is split by what each half needs.

* **W1, `Simulates`: the untyped half, at a scope.** `ScopedComplete` without `model_instance`,
  plus three facts about holes. A pair reads the holes of its fields at `arg t i`, outside every
  scope its caller has, so the field type must say (a) that a hole in scope is good
  (`hole_good`), (b) what a hole means (`sem_hole`, the decoder at the hole's term) and (c) that
  a hole whose term decodes probes to a value (`hole_complete`, P4's `HoleComplete`). Nothing
  here mentions a context or a type code.
* **W2, the typed half.** For a context `Γ`, a compatible well-scoped map and a typed term whose
  probe is a value: an instance under the specified model `smodel Γ D` (`wellTyped_instance`).
* **W3: one interface for every type.** The typed half asks nothing a type with `TermTyping`
  doesn't already give (step R2's Z12), so since step P6 it is a lemma, not a class (step P5's
  `TypedInstance` and its one instance are retired, doc/TASK-P6.md J7). Scalars keep `Completes`
  and its untyped `has_instance`; where the premises of both hold, the typed existence has the
  untyped conclusion's shape (`wellTyped_instance_untyped`).

**The search (W4).** `searchAt_wellScoped_sim` (W3 of step 2c from `Simulates`),
`searchAt_typed_sound` (S3 with S2 for a typed program: every answer's instance under the joint
model is a value of the program under that **one** valuation, so an answer of the well-typed
relation `answers Γ P`). These restate `searchAt_wellScoped`, `searchAt_has_instance` and
`searchAt_answers_good` over the split interface; the originals are unchanged.
-/

namespace KicsLean

open DecisionMap

/-! ## W1: the untyped half -/

/-- **W1.** A lifted type the search simulates along a valuation, at every scope, with no typing.
`ScopedComplete` without `model_instance`, and three facts about holes (see the module doc). -/
class Simulates (α : Type) (β : outParam Type) [NonDet α] [Normalize α] [Semantics α β] where
  Good : Scope → α → Prop
  Scoped : Scope → α → Prop
  good_scoped : ∀ {Γ : Scope} {t : α}, Good Γ t → Scoped Γ t
  /-- A hole in scope is good. -/
  hole_good : ∀ {Γ : Scope} {i : ID}, InScope Γ i → Good Γ (NonDet.hole i)
  /-- The meaning of a hole is the decoder at its term. -/
  sem_hole : ∀ (σ : Valuation) (i : ID),
    Semantics.sem σ (NonDet.hole i : α) = .ofOption (Semantics.decode α (σ i))
  /-- S1 on probes. -/
  agree : ∀ {σ : Valuation} {D : DecisionMap} {Γ : Scope} {t a : α}, Models σ D → Scoped Γ t →
    ScopeSat σ Γ → Normalize.probe D t = .value a → Semantics.sem σ t = Semantics.sem σ a
  /-- W3, one node. -/
  children_ws : ∀ {D : DecisionMap} {Γ : Scope} {t : α}, D.WellScoped → Good Γ t →
    ScopeIn D Γ → ∀ D' ∈ children D (Normalize.probe D t), D'.WellScoped
  /-- The search along a valuation, one node. -/
  simulate : ∀ {D : DecisionMap} {σ : Valuation} {Γ : Scope} {t : α} {v : β}, D.WellScoped →
    Coherent σ → (σ ⊨ D) → Good Γ t → ScopeIn D Γ → ScopeSat σ Γ →
    Semantics.sem σ t = .value v →
    (∃ a, Normalize.probe D t = .value a) ∨
    ∃ D', D' ∈ children D (Normalize.probe D t) ∧ D'.WellScoped ∧ (σ ⊨ D')
  /-- W2 at an arbitrary ID (P4's `HoleComplete`): a hole whose term under `σ` decodes probes to
  a value, under every well-scoped map that `σ` satisfies. -/
  hole_complete : ∀ {D : DecisionMap} {σ : Valuation} {j : ID} {v : β}, D.WellScoped →
    Coherent σ → (σ ⊨ D) → Defined σ j → Semantics.decode α (σ j) = some v →
    ∃ a, Normalize.probe D (NonDet.hole j : α) = .value a

/-! ### Scalars -/

section Scalars

variable {D : DecisionMap} {σ : Valuation}

/-- `N.L`'s holes are complete (`N.L.resolve_complete`). -/
theorem N.L.hole_complete {j : ID} {v : Nat} (hD : D.WellScoped) (hc : Coherent σ) (hs : σ ⊨ D)
    (hj : Defined σ j) (hv : N.L.decode (σ j) = some v) :
    ∃ a, N.L.probe D (.hole j) = .value a := by
  obtain ⟨r₀, hr₀⟩ := hD.acyclic
  obtain ⟨r, hr, hb⟩ := exists_bounded_rank hr₀
  exact N.L.resolve_complete hD hc hs hr hb (D.length + 1) j v hj
    (by have := hb (D.canon j); omega) hv

/-- `Bool.L`'s holes are complete. -/
theorem Bool.L.hole_complete {j : ID} {v : Bool} (hD : D.WellScoped) (hc : Coherent σ)
    (hs : σ ⊨ D) (hj : Defined σ j) (hv : Bool.L.decode (σ j) = some v) :
    ∃ a, Bool.L.probe D (.hole j) = .value a := by
  have hm := hD.models hc hs
  have hei := (canon_agree hm hj).2
  show ∃ a, Bool.L.resolve D j = .value a
  simp only [Bool.L.resolve]
  rcases hl : D.lookup (D.canon j) with _ | ⟨k, a⟩ | j'
  · exact ⟨_, rfl⟩
  · have hk := holds_ctor (hs _ (lookup_mem hl))
    simp only at hk
    rw [hei] at hk
    match hg : σ j, hv with
    | .app 0 [], _ =>
      rw [hg] at hk; simp at hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨_, rfl⟩
    | .app 1 [], _ =>
      rw [hg] at hk; simp at hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨_, rfl⟩
  · exact absurd hl (lookup_canon_ne_alias hD j j')

end Scalars

instance : Simulates N.L Nat where
  Good := N.L.Good
  Scoped := N.L.Scoped
  good_scoped h := h.scoped
  hole_good h := .hole h
  sem_hole _ _ := rfl
  agree hm ht hΓ h := ScopedComplete.agree hm ht hΓ h
  children_ws hD ht hΓ := ScopedComplete.children_ws hD ht hΓ
  simulate hD hc hs ht hΓ hΓσ hv := ScopedComplete.simulate hD hc hs ht hΓ hΓσ hv
  hole_complete hD hc hs hj hv := N.L.hole_complete hD hc hs hj hv

instance : Simulates Bool.L Bool where
  Good := Bool.L.Good
  Scoped := Bool.L.Scoped
  good_scoped h := h.scoped
  hole_good h := .hole h
  sem_hole _ _ := rfl
  agree hm ht hΓ h := ScopedComplete.agree hm ht hΓ h
  children_ws hD ht hΓ := ScopedComplete.children_ws hD ht hΓ
  simulate hD hc hs ht hΓ hΓσ hv := ScopedComplete.simulate hD hc hs ht hΓ hΓσ hv
  hole_complete hD hc hs hj hv := Bool.L.hole_complete hD hc hs hj hv

/-! ## W2: the typed half -/

/-- **W2, the typed existence of an instance (a lemma since step P6, J7).** A typed term whose
probe under a compatible well-scoped map is a value has an instance under the joint model
`smodel Γ D` (which is coherent, satisfies the map and is well-typed, `smodel_spec`). It holds
for every type with `TermTyping` (step R2's Z12, `wellTyped_has_instance`): the scalars, the
reference `Pair.L`, the owner's pair, and any type whose typing is given. Step P5 stated it as
a class, `TypedInstance`, with this one instance; the class asked nothing that `TermTyping`
doesn't give, so step P6 retired it (doc/TASK-P6.md J7). -/
theorem wellTyped_instance {α β : Type} [NonDet α] [Normalize α] [Semantics α β]
    [TermTyping α β] {Γ : TypingCtx} {D : DecisionMap} {t a : α} (hD : D.WellScoped)
    (hC : Compatible Γ D) (ht : TermTyping.Typed Γ t) (h : Normalize.probe D t = .value a) :
    ∃ v, Instance (smodel Γ D) a v :=
  let ⟨v, _, _, hv⟩ := wellTyped_has_instance hD hC ht h
  ⟨v, hv⟩

/-- **G2, agreement with the untyped form.** Where the typed premises hold, the typed existence
gives the conclusion of `Completes.has_instance`: a coherent valuation that satisfies the map, and
an instance under it, here a well-typed one. (Step P5's `TypedInstance.untyped`.) -/
theorem wellTyped_instance_untyped {α β : Type} [NonDet α] [Normalize α] [Semantics α β]
    [TermTyping α β] {Γ : TypingCtx} {D : DecisionMap} {t a : α}
    (hD : D.WellScoped) (hC : Compatible Γ D) (ht : TermTyping.Typed Γ t)
    (h : Normalize.probe D t = .value a) :
    ∃ (σ : Valuation) (v : β), Coherent σ ∧ (σ ⊨ D) ∧ WellTypedValuation Γ σ ∧ Instance σ a v :=
  let ⟨hc, hs, hσ⟩ := smodel_spec hD hC
  let ⟨v, hv⟩ := wellTyped_instance hD hC ht h
  ⟨smodel Γ D, v, hc, hs, hσ, hv⟩

/-- **G2, scalars: both forms.** For a typed, good number term under a compatible well-scoped map,
the untyped obligation (`Completes`, under `DecisionMap.model`) and the typed one (under
`smodel Γ D`) both give an instance. -/
theorem N.L.both_forms {Γ : TypingCtx} {D : DecisionMap} {t a : N.L} (hD : D.WellScoped)
    (hC : Compatible Γ D) (hg : Completes.Good t) (ht : TermTyping.Typed Γ t)
    (h : Normalize.probe D t = .value a) :
    (∃ (σ : Valuation) (v : Nat), Coherent σ ∧ (σ ⊨ D) ∧ Instance σ a v) ∧
    ∃ v, Instance (smodel Γ D) a v :=
  ⟨Completes.has_instance hg hD h, wellTyped_instance hD hC ht h⟩

/-- **G2, scalars: both forms**, for bits. -/
theorem Bool.L.both_forms {Γ : TypingCtx} {D : DecisionMap} {t a : Bool.L} (hD : D.WellScoped)
    (hC : Compatible Γ D) (hg : Completes.Good t) (ht : TermTyping.Typed Γ t)
    (h : Normalize.probe D t = .value a) :
    (∃ (σ : Valuation) (v : Bool), Coherent σ ∧ (σ ⊨ D) ∧ Instance σ a v) ∧
    ∃ v, Instance (smodel Γ D) a v :=
  ⟨Completes.has_instance hg hD h, wellTyped_instance hD hC ht h⟩

/-! ## The search over the split interface (W4) -/

section Search

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]

/-- **W3 (restated).** Every map a round of a program good at the empty scope reports is
well-scoped (`searchAt_wellScoped`, from `Simulates` instead of `Completes`). -/
theorem searchAt_wellScoped_sim (P : Program α) (n budget : Nat)
    (hG : Simulates.Good [] (P n Supply.root)) :
    ∀ a ∈ (searchAt P n budget).answers, a.map.WellScoped := by
  intro a ha
  simp only [searchAt, List.mem_reverse] at ha
  exact bfs_answers_inv _ DecisionMap.WellScoped
    (fun _ hD => Simulates.children_ws hD hG (ScopeIn.nil _)) _ _ _ _
    (by simp [DecisionMap.wellScoped_nil]) (fun _ h => by simp at h) a ha

omit [NonDet α] in
/-- The probe of a reported answer's map gives the answer (from `searchAt_sound`). -/
theorem searchAt_probe (P : Program α) (n budget : Nat) :
    ∀ a ∈ (searchAt P n budget).answers,
      Normalize.probe a.map (P n Supply.root) = .value a.value := by
  intro a ha
  have he := searchAt_sound P n budget a ha
  simp only [eval] at he
  cases hq : Normalize.probe a.map (P n Supply.root) <;> rw [hq] at he <;>
    simp_all [Probe.toOutcome]

/-- **S2 (restated).** Under a coherent `σ` that satisfies a reported map, an instance of the
answer is a value of the program under the same `σ` (`Simulates.agree` at the empty scope). -/
theorem searchAt_agree (P : Program α) (n budget : Nat)
    (hG : Simulates.Good [] (P n Supply.root)) :
    ∀ a ∈ (searchAt P n budget).answers, ∀ (σ : Valuation) (v : β), Coherent σ →
      (σ ⊨ a.map) → Instance σ a.value v → Semantics.sem σ (P n Supply.root) = .value v := by
  intro a ha σ v hc hs hv
  have hws := searchAt_wellScoped_sim P n budget hG a ha
  exact (Simulates.agree (hws.models hc hs) (Simulates.good_scoped hG) (ScopeSat.nil σ)
    (searchAt_probe P n budget a ha)).trans hv

/-- **S2 for typed programs.** Every well-typed instance of a reported answer is an answer of the
well-typed relation. -/
theorem searchAt_typed_answers {Γ : TypingCtx} (P : Program α) (n budget : Nat)
    (hG : Simulates.Good [] (P n Supply.root)) :
    ∀ a ∈ (searchAt P n budget).answers, ∀ (σ : Valuation) (v : β), Coherent σ →
      WellTypedValuation Γ σ → (σ ⊨ a.map) → Instance σ a.value v → answers Γ P v :=
  fun a ha σ v hc hσ hs hv => ⟨n, σ, hc, hσ, searchAt_agree P n budget hG a ha σ v hc hs hv⟩

/-- **C1 (restated).** If round `n` of a program good at the empty scope is exhaustive, every
coherent `σ` and `v` with `sem σ (P n s₀) = value v` have a reported answer `(a, D)` with
`σ ⊨ D` and `v = a[σ]` (`searchAt_complete`, from `Simulates.simulate` and `Simulates.agree`
instead of `Completes`). For a pair this is where P4's one step and the fields' hole completeness
are used. -/
theorem searchAt_complete_sim (P : Program α) (n budget : Nat)
    (hG : Simulates.Good [] (P n Supply.root))
    (hex : (searchAt P n budget).flags.exhaustive = true)
    (σ : Valuation) (v : β) (hc : Coherent σ)
    (hv : Semantics.sem σ (P n Supply.root) = .value v) :
    ∃ a ∈ (searchAt P n budget).answers, (σ ⊨ a.map) ∧ Instance σ a.value v := by
  have hcut : (bfs (P n Supply.root) budget [[]] [] ⟨[], Flags.none, 0⟩).flags.budgetCut =
      false := by
    simp only [searchAt, Flags.exhaustive, Bool.and_eq_true, Bool.not_eq_true'] at hex
    exact hex.1.2
  let I : DecisionMap → Prop := fun D => D.WellScoped ∧ (σ ⊨ D)
  obtain ⟨x, hx, ⟨hws, hsx⟩, hpx⟩ := bfs_covers (P n Supply.root) I
    (fun D ⟨hD, hs⟩ => by
      rcases Simulates.simulate hD hc hs hG (ScopeIn.nil D) (ScopeSat.nil σ) hv with
        h | ⟨D', h1, h2, h3⟩
      · exact .inl h
      · exact .inr ⟨D', h1, h2, h3⟩)
    budget [[]] [] _ hcut [] (by simp)
    ⟨DecisionMap.wellScoped_nil, fun _ h => by cases h⟩
  refine ⟨x, by simpa [searchAt] using hx, hsx, ?_⟩
  have := Simulates.agree (hws.models hc hsx) (Simulates.good_scoped hG) (ScopeSat.nil σ) hpx
  unfold Instance; rw [← this]; exact hv

variable [TermTyping α β]

/-- **G5, generic: soundness of the search on a typed program.** Every answer of a round of a
program that is good at the empty scope and typed in `Γ` has a well-scoped, compatible map, and
an instance under the one valuation `smodel Γ a.map`, which is coherent, well-typed and satisfies
the map; under that same valuation the program has that value, so it is an answer of the
well-typed relation (`answers Γ P`). -/
theorem searchAt_typed_sound {Γ : TypingCtx} (P : Program α) (n budget : Nat)
    (hG : Simulates.Good [] (P n Supply.root)) (ht : TermTyping.Typed Γ (P n Supply.root)) :
    ∀ a ∈ (searchAt P n budget).answers, a.map.WellScoped ∧ Compatible Γ a.map ∧
      ∃ v, Coherent (smodel Γ a.map) ∧ WellTypedValuation Γ (smodel Γ a.map) ∧
        (smodel Γ a.map ⊨ a.map) ∧ Instance (smodel Γ a.map) a.value v ∧
        Semantics.sem (smodel Γ a.map) (P n Supply.root) = .value v ∧ answers Γ P v := by
  intro a ha
  have hws := searchAt_wellScoped_sim P n budget hG a ha
  have hC := searchAt_compatible P n budget ht a ha
  obtain ⟨hc, hs, hσ⟩ := smodel_spec hws hC
  obtain ⟨v, hv⟩ := wellTyped_instance hws hC ht (searchAt_probe P n budget a ha)
  have hP := searchAt_agree P n budget hG a ha _ v hc hs hv
  exact ⟨hws, hC, v, hc, hσ, hs, hv, hP, n, _, hc, hσ, hP⟩

end Search

end KicsLean

/-! ## Axiom pins -/

/-- info: 'KicsLean.wellTyped_instance_untyped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.wellTyped_instance_untyped
/-- info: 'KicsLean.N.L.both_forms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.N.L.both_forms
/-- info: 'KicsLean.searchAt_wellScoped_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.searchAt_wellScoped_sim
/-- info: 'KicsLean.searchAt_typed_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.searchAt_typed_sound
/-- info: 'KicsLean.searchAt_complete_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.searchAt_complete_sim
/-- info: 'KicsLean.searchAt_typed_answers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KicsLean.searchAt_typed_answers
