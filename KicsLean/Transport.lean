import KicsLean.SearchSound
theorem CleapLibraryModule.KicsLean.Transport.runtime : True := trivial

/-!
# KicsLean.Transport: runtime instances by isomorphism (step 3i, I0, J1)

A generated lifted type (such as the `N.L` that `deriving Lifted` makes for a user's Peano
type) has the same shape as a hand-written reference type (`KicsLean.N.L`), whose
instances and laws are proved. Decision J1 of doc/TASK-3i.md gets the generated type's
instances by **transport** across an isomorphism, instead of generating every proof again.

* `RefIso α ρ`: `toRef : α → ρ` and `ofRef : ρ → α`, mutually inverse.
* `ValIso β β'`: the same for ground values (the user's `N` against `Nat`).

From a reference type with `Normalize`, `Semantics`, `ApproxOrder`, `Agrees`, `Completes`,
`LawfulProbe` and `Unify`, the definitions below build each instance for `α`. Each is a
plain definition (not a global instance), so that a generated type opts in explicitly and
instance search can't loop between a type and its reference.

The transported instances are defined through `toRef`, so their laws follow from the
reference's by rewriting with the round trips. `Transport.answers_iff` relates the two
denotations.
-/

namespace KicsLean

/-- The two maps between a lifted type `α` and its reference type `ρ`, without the proofs.
The computational instances (`normalize`, `semantics`, `approxOrder`, `unify`) take only
these, so a generated instance built from them stays free of axioms (the audit's rule G3);
the proofs live in `RefIso`. -/
structure RefMaps (α ρ : Type) where
  toRef : α → ρ
  ofRef : ρ → α

/-- A lifted type `α` isomorphic to the reference type `ρ`. -/
structure RefIso (α ρ : Type) extends RefMaps α ρ where
  of_to : ∀ a, ofRef (toRef a) = a
  to_of : ∀ r, toRef (ofRef r) = r

/-- Ground values `β` isomorphic to the reference's ground values `β'`. -/
structure ValIso (β β' : Type) where
  fwd : β' → β
  bwd : β → β'
  fwd_bwd : ∀ b, fwd (bwd b) = b
  bwd_fwd : ∀ b, bwd (fwd b) = b

namespace Transport

variable {α ρ β β' : Type}

theorem Probe.map_map {γ δ ε : Type} (f : γ → δ) (g : δ → ε) (p : Probe γ) :
    (p.map f).map g = p.map (g ∘ f) := by
  cases p <;> rfl

theorem Probe.map_id' {γ : Type} (f : γ → γ) (hf : ∀ x, f x = x) (p : Probe γ) :
    p.map f = p := by
  cases p <;> simp [Probe.map, hf]

theorem Probe.map_eq_value {γ δ : Type} {f : γ → δ} {p : Probe γ} {d : δ}
    (h : p.map f = .value d) : ∃ c, p = .value c ∧ f c = d := by
  cases p <;> simp [Probe.map] at h
  exact ⟨_, rfl, h⟩

theorem children_map {γ δ : Type} (D : DecisionMap) (f : γ → δ) (p : Probe γ) :
    children D (p.map f) = children D p := by
  cases p <;> rfl

theorem Sem.map_eq_value {γ δ : Type} {f : γ → δ} {s : Sem γ} {d : δ}
    (h : s.map f = .value d) : ∃ c, s = .value c ∧ f c = d := by
  cases s <;> simp [Sem.map] at h
  exact ⟨_, rfl, h⟩

/-! ## The instances -/

/-- `Normalize` by transport: probe the reference term and map back. -/
@[instance_reducible] def normalize [Normalize ρ] (I : RefMaps α ρ) : Normalize α :=
  ⟨fun D t => (Normalize.probe D (I.toRef t)).map I.ofRef⟩

/-- `Semantics` by transport: decode and evaluate through the reference, then map the
ground value with `fwd` (`ValIso.fwd`). -/
@[instance_reducible] def semantics [Semantics ρ β'] (I : RefMaps α ρ) (fwd : β' → β) : Semantics α β :=
  ⟨fun g => (Semantics.decode ρ g).map fwd, fun σ t => (Semantics.sem σ (I.toRef t)).map fwd⟩

/-- `ApproxOrder` by transport. -/
@[instance_reducible] def approxOrder [ApproxOrder ρ] (I : RefMaps α ρ) : ApproxOrder α :=
  ⟨fun a b => ApproxOrder.le (I.toRef a) (I.toRef b)⟩

/-- `Unify` by transport: unify the reference terms. -/
@[instance_reducible] def unify [Unify ρ] (I : RefMaps α ρ) : Unify α :=
  ⟨fun i b bs k => Unify.bindK i (I.toRef b) bs k,
   fun a b bs k => Unify.unifyK (I.toRef a) (I.toRef b) bs k⟩

section Laws

variable [Normalize ρ] [Semantics ρ β'] (I : RefIso α ρ) (V : ValIso β β')

theorem probe_eq (D : DecisionMap) (t : α) :
    @Normalize.probe α (normalize I.toRefMaps) D t = (Normalize.probe D (I.toRef t)).map I.ofRef := rfl

omit [Normalize ρ] in
theorem sem_eq (σ : Valuation) (t : α) :
    @Semantics.sem α β (semantics I.toRefMaps V.fwd) σ t = (Semantics.sem σ (I.toRef t)).map V.fwd := rfl

/-- A value of the transported probe is the image of a value of the reference probe. -/
theorem probe_value {D : DecisionMap} {t a : α}
    (h : @Normalize.probe α (normalize I.toRefMaps) D t = .value a) :
    Normalize.probe D (I.toRef t) = .value (I.toRef a) := by
  rw [probe_eq] at h
  obtain ⟨c, hc, rfl⟩ := Probe.map_eq_value h
  rw [hc, I.to_of]

theorem eval_value {D : DecisionMap} {t a : α}
    (h : @eval α (normalize I.toRefMaps) D t = .value a) : eval D (I.toRef t) = .value (I.toRef a) := by
  have hp : @Normalize.probe α (normalize I.toRefMaps) D t = .value a := by
    simp only [eval] at h
    cases hq : @Normalize.probe α (normalize I.toRefMaps) D t <;> rw [hq] at h <;>
      simp_all [Probe.toOutcome]
  simp only [eval, probe_value I hp, Probe.toOutcome]

/-- `Agrees` by transport. -/
@[instance_reducible] def agrees [Agrees ρ β'] : @Agrees α β (normalize I.toRefMaps) (semantics I.toRefMaps V.fwd) :=
  @Agrees.mk α β (normalize I.toRefMaps) (semantics I.toRefMaps V.fwd) (fun t => Agrees.Scoped (I.toRef t))
    fun hD hc hs ht he => by
      show (Semantics.sem _ (I.toRef _)).map V.fwd = (Semantics.sem _ (I.toRef _)).map V.fwd
      rw [Agrees.agree hD hc hs ht (eval_value I he)]

/-- `Completes` by transport. -/
@[instance_reducible] def completes [Agrees ρ β'] [Completes ρ β'] :
    @Completes α β (normalize I.toRefMaps) (semantics I.toRefMaps V.fwd) (agrees I V) :=
  @Completes.mk α β (normalize I.toRefMaps) (semantics I.toRefMaps V.fwd) (agrees I V)
    (fun t => Completes.Good (I.toRef t))
    (fun h => Completes.good_scoped (α := ρ) h)
    (fun ht hD D' hD' => by
      rw [probe_eq, children_map] at hD'
      exact Completes.children_ws ht hD D' hD')
    (fun {D σ t v} ht hD hc hs hv => by
      rw [sem_eq] at hv
      obtain ⟨v', hv', _⟩ := Sem.map_eq_value hv
      rcases Completes.simulate ht hD hc hs hv' with ⟨a, ha⟩ | ⟨D', h1, h2, h3⟩
      · exact .inl ⟨I.ofRef a, by rw [probe_eq, ha]; rfl⟩
      · exact .inr ⟨D', by rw [probe_eq, children_map]; exact h1, h2, h3⟩)
    (fun {D t a} ht hD hp => by
      obtain ⟨σ, v', hc, hs, hi⟩ := Completes.has_instance ht hD (probe_value I hp)
      refine ⟨σ, V.fwd v', hc, hs, ?_⟩
      show (Semantics.sem σ (I.toRef a)).map V.fwd = _
      unfold Instance at hi
      rw [hi]; rfl)

/-- `LawfulProbe` by transport. -/
theorem lawfulProbe [ApproxOrder ρ] [LawfulProbe ρ] :
    @LawfulProbe α (normalize I.toRefMaps) (approxOrder I.toRefMaps) :=
  @LawfulProbe.mk α (normalize I.toRefMaps) (approxOrder I.toRefMaps) fun D t t' h => by
    rcases LawfulProbe.probe_approx (α := ρ) D h with h | h
    · exact .inl (by rw [probe_eq, h]; rfl)
    · exact .inr (by rw [probe_eq, probe_eq, h])

omit [Normalize ρ] in
/-- The denotation by transport: `v` is an answer of `P` exactly when it is the image of an
answer of the reference program `toRef ∘ P`. -/
theorem answers_iff (P : Program α) (v : β) :
    @answersRaw α β (semantics I.toRefMaps V.fwd) P v ↔
      ∃ v', answersRaw (fun n s => I.toRef (P n s)) v' ∧ V.fwd v' = v := by
  constructor
  · rintro ⟨n, σ, hc, hv⟩
    rw [sem_eq] at hv
    obtain ⟨v', hv', rfl⟩ := Sem.map_eq_value hv
    exact ⟨v', ⟨n, σ, hc, hv'⟩, rfl⟩
  · rintro ⟨v', ⟨n, σ, hc, hv'⟩, rfl⟩
    exact ⟨n, σ, hc, by rw [sem_eq, hv']; rfl⟩

end Laws

end Transport

end KicsLean
