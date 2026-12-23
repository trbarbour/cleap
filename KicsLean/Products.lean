import KicsLean.Completeness
import KicsLean.SearchSound
theorem CleapLibraryModule.KicsLean.Products.runtime : True := trivial

/-!
# KicsLean.Products: search completeness for tuple products (step R2, Z15)

doc/TASK-R2.md, R2.4, Y8; doc/DESIGN.md L4, L17.

The coverage theorem of step R1 (`Refining.covers_iff`, K4) needs `Agrees`, `Completes` and
`LawfulProbe` for the program's type. This module gives them for `Pair.L α β`, for components
that have the per-node lemmas of `N.L` and `Bool.L` at every scope (`ScopedComplete`).

**Tuples only (Y8).** The pair level of a good term has no holes: products are built by `mk`,
selected by choices and guarded, but no variable has a product type code. Variables of product type code
need the well-typed model (`KicsLean/SortedSearch.lean`), because `DecisionMap.model` gives an open
pair hole `app 0 []`, which is no pair (`SortedTests.freePair_untyped_fails`). Here every hole
is a component's, and `has_instance` uses `DecisionMap.model` through the components'
`model_instance`. For `N.L` and `Bool.L` components that is sound because constructor 0 of both
is nullary: the coincidence REVIEW-24-36 §2 warns of. It holds for every pair of components
whose undecided holes the untyped model can fill, and the well-typed path does not depend on it.
-/

namespace KicsLean

open DecisionMap

/-! ## Components -/

/-- The per-node lemmas of `Completeness.lean` and `Agreement.lean`, at every scope: what a
component of a tuple needs. Instances: `N.L`, `Bool.L`, and `Pair.L` itself. -/
class ScopedComplete (α : Type) (β : outParam Type) [Normalize α] [Semantics α β] where
  Good : Scope → α → Prop
  Scoped : Scope → α → Prop
  good_scoped : ∀ {Γ : Scope} {t : α}, Good Γ t → Scoped Γ t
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
  /-- A value has an instance under the untyped model. -/
  model_instance : ∀ {D : DecisionMap} {Γ : Scope} {t a : α}, D.WellScoped → Good Γ t →
    ScopeIn D Γ → Normalize.probe D t = .value a → ∃ v, Semantics.sem D.model a = .value v

instance : ScopedComplete N.L Nat where
  Good := N.L.Good
  Scoped := N.L.Scoped
  good_scoped h := h.scoped
  agree hm ht hΓ h := N.L.probe_agree hm ht _ hΓ h
  children_ws hD ht hΓ := N.L.children_wellScoped hD ht hΓ
  simulate hD hc hs ht hΓ hΓσ hv := N.L.simulate hD hc hs ht _ hΓ hΓσ hv
  model_instance hD ht hΓ h := N.L.nf_instance hD (N.L.probe_nf hD ht hΓ h)

instance : ScopedComplete Bool.L Bool where
  Good := Bool.L.Good
  Scoped := Bool.L.Scoped
  good_scoped h := h.scoped
  agree hm ht hΓ h := Bool.L.probe_agree hm ht _ hΓ h
  children_ws hD ht hΓ := Bool.L.children_wellScoped hD ht hΓ
  simulate hD hc hs ht hΓ hΓσ hv := Bool.L.simulate hD hc hs ht _ hΓ hΓσ hv
  model_instance hD ht hΓ h := Bool.L.nf_instance hD (Bool.L.probe_nf hD ht hΓ h)

/-! ## Probes and results of pairs -/

theorem children_seq2 {α β γ : Type} {D : DecisionMap} (f : α → β → γ) (p : Probe α)
    (q : Probe β) : children D (Probe.seq2 f p q) =
      match p with
      | .value _ => children D q
      | _ => children D p := by
  cases p <;> cases q <;> rfl

theorem Sem.seq2_value {α β γ : Type} {f : α → β → γ} {p : Sem α} {q : Sem β} {v : γ}
    (h : Sem.seq2 f p q = .value v) : ∃ a b, p = .value a ∧ q = .value b ∧ v = f a b := by
  cases p with
  | value a =>
    cases q with
    | value b => simp only [Sem.seq2, Sem.map, Sem.value.injEq] at h; exact ⟨a, b, rfl, rfl, h.symm⟩
    | _ => simp [Sem.seq2, Sem.map] at h
  | _ => simp [Sem.seq2] at h

theorem Probe.seq2_value' {α β γ : Type} {f : α → β → γ} {p : Probe α} {q : Probe β} {v : γ}
    (h : Probe.seq2 f p q = .value v) : ∃ a b, p = .value a ∧ q = .value b ∧ v = f a b := by
  cases p with
  | value a =>
    cases q with
    | value b =>
      simp only [Probe.seq2, Probe.map, Probe.value.injEq] at h; exact ⟨a, b, rfl, rfl, h.symm⟩
    | _ => simp [Probe.seq2, Probe.map] at h
  | _ => simp [Probe.seq2] at h

/-! ## Tuples -/

section Tuple

variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [ScopedComplete α α']
  [NonDet β] [Normalize β] [Semantics β β'] [ScopedComplete β β']

/-- Good tuples (Y8): good components, choices and guards as for `N.L`, **no pair hole**. -/
inductive Pair.L.Good : Scope → Pair.L α β → Prop
  | mk {Γ : Scope} {a : α} {b : β} : ScopedComplete.Good Γ a → ScopedComplete.Good Γ b →
      Pair.L.Good Γ (.mk a b)
  | choice {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → Pair.L α β} : InScope Γ i →
      (∀ k a, nth ars k = some a → Pair.L.Good ((i, a) :: Γ) (alts k)) →
      Pair.L.Good Γ (.choice i ars alts)
  | fail {Γ : Scope} : Pair.L.Good Γ .fail
  | guard {Γ : Scope} {g : ID} {c : Constraint} {x : Pair.L α β} : GuardOK Γ c →
      Pair.L.Good Γ x → Pair.L.Good Γ (.guard g c x)
  | cut {Γ : Scope} : Pair.L.Good Γ .cut

/-- Scoped tuples (G10). -/
inductive Pair.L.Scoped : Scope → Pair.L α β → Prop
  | mk {Γ : Scope} {a : α} {b : β} : ScopedComplete.Scoped Γ a → ScopedComplete.Scoped Γ b →
      Pair.L.Scoped Γ (.mk a b)
  | choice {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → Pair.L α β} : InScope Γ i →
      (∀ k a, nth ars k = some a → Pair.L.Scoped ((i, a) :: Γ) (alts k)) →
      Pair.L.Scoped Γ (.choice i ars alts)
  | fail {Γ : Scope} : Pair.L.Scoped Γ .fail
  | guard {Γ : Scope} {g : ID} {c : Constraint} {x : Pair.L α β} : c.Scoped Γ →
      Pair.L.Scoped Γ x → Pair.L.Scoped Γ (.guard g c x)
  | cut {Γ : Scope} : Pair.L.Scoped Γ .cut

omit [NonDet α] [NonDet β] in
theorem Pair.L.Good.scoped {Γ : Scope} {t : Pair.L α β} (h : Pair.L.Good Γ t) :
    Pair.L.Scoped Γ t := by
  induction h with
  | mk ha hb => exact .mk (ScopedComplete.good_scoped ha) (ScopedComplete.good_scoped hb)
  | choice hi _ ih => exact .choice hi ih
  | fail => exact .fail
  | guard hc _ ih => exact .guard hc.1 ih
  | cut => exact .cut

theorem ScopeIn.cons_decided {D : DecisionMap} {Γ : Scope} (hΓ : ScopeIn D Γ) {i : ID}
    {k a : Nat} (hl : D.lookup (D.canon i) = some (.ctor k a)) : ScopeIn D ((i, a) :: Γ) := by
  intro p b hpb
  rcases List.mem_cons.mp hpb with he | hpb
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact ⟨k, hl⟩
  · exact hΓ _ _ hpb

variable {σ : Valuation} {D : DecisionMap}

/-- S1 on tuples. -/
theorem Pair.L.probe_agree (hm : Models σ D) {Γ : Scope} {t : Pair.L α β}
    (ht : Pair.L.Scoped Γ t) :
    ∀ a, ScopeSat σ Γ → Pair.L.probe D t = .value a → Pair.L.sem σ t = Pair.L.sem σ a := by
  induction ht with
  | mk ha hb =>
    intro a hΓ h
    obtain ⟨a₁, b₁, h₁, h₂, rfl⟩ := Probe.seq2_value' h
    simp only [Pair.L.sem]
    rw [ScopedComplete.agree hm ha hΓ h₁, ScopedComplete.agree hm hb hΓ h₂]
  | @choice Γ i ars alts hi _ ih =>
    intro a hΓ h
    have hdi := hi.defined hΓ
    simp only [Pair.L.probe] at h
    split at h
    · cases h
    · rename_i d hl
      split at h
      · rename_i k hp
        obtain ⟨hch, a', hars, har⟩ := choose_of_pick hm hdi hl hp
        simp only [Pair.L.sem, hch]
        refine ih k a' hars a ?_ h
        intro j b hjb
        rcases List.mem_cons.mp hjb with he | hjb
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact har
        · exact hΓ _ _ hjb
      · cases h
  | fail => intro a _ h; cases h
  | guard hc _ ih =>
    intro a hΓ h
    simp only [Pair.L.probe] at h
    split at h
    · rename_i hok
      simp only [Pair.L.sem, Constraint.gate_eq_of_holds (checkConstraint_ok_holds hm hok hc hΓ)]
      exact ih a hΓ h
    · cases h
    · cases h
    · cases h
  | cut => intro a _ h; cases h

/-- W3, one node, on tuples. -/
theorem Pair.L.children_wellScoped (hD : D.WellScoped) {Γ : Scope} {t : Pair.L α β}
    (ht : Pair.L.Good Γ t) : ScopeIn D Γ → ∀ D' ∈ children D (Pair.L.probe D t),
      D'.WellScoped := by
  induction ht with
  | mk ha hb =>
    intro hΓ D' h
    simp only [Pair.L.probe] at h
    rw [children_seq2] at h
    split at h
    · exact ScopedComplete.children_ws hD hb hΓ D' h
    · exact ScopedComplete.children_ws hD ha hΓ D' h
  | @choice Γ i ars alts hi _ ih =>
    intro hΓ D' h
    simp only [Pair.L.probe] at h
    split at h
    · rename_i hl
      exact branchMaps_wellScoped hD (Reach.scoped_canon hD rfl (hi.reach hΓ)) hl ars 0 D' h
    · rename_i d hl
      split at h
      · rename_i k hp
        cases d with
        | alias _ => simp [Decision.pick] at hp
        | ctor k' a' =>
          simp only [Decision.pick] at hp
          split at hp
          · rename_i hars
            cases hp
            exact ih k a' hars (ScopeIn.cons_decided hΓ hl) D' h
          · cases hp
      · simp [children] at h
  | fail => intro _ _ h; simp [Pair.L.probe, children] at h
  | @guard Γ g c x hg _ ih =>
    intro hΓ D' h
    simp only [Pair.L.probe] at h
    split at h
    · exact ih hΓ D' h
    · simp [children] at h
    · simp [children] at h
    · rename_i j D₁ hmiss
      simp only [children, List.mem_singleton] at h
      subst h
      exact checkConstraint_ws hD hg hΓ hmiss
  | cut => intro _ _ h; simp [Pair.L.probe, children] at h

/-- The search along a valuation, one node, on tuples. -/
theorem Pair.L.simulate (hD : D.WellScoped) (hc : Coherent σ) (hs : σ ⊨ D)
    {Γ : Scope} {t : Pair.L α β} (ht : Pair.L.Good Γ t) :
    ∀ v, ScopeIn D Γ → ScopeSat σ Γ → Pair.L.sem σ t = .value v →
      (∃ a, Pair.L.probe D t = .value a) ∨
      ∃ D', D' ∈ children D (Pair.L.probe D t) ∧ D'.WellScoped ∧ (σ ⊨ D') := by
  have hm := hD.models hc hs
  induction ht with
  | @mk Γ a b ha hb =>
    intro v hΓ hΓσ h
    simp only [Pair.L.sem] at h
    obtain ⟨va, vb, hva, hvb, rfl⟩ := Sem.seq2_value h
    rcases ScopedComplete.simulate hD hc hs ha hΓ hΓσ hva with ⟨a₁, ha₁⟩ | ⟨D', hD', h'⟩
    · rcases ScopedComplete.simulate hD hc hs hb hΓ hΓσ hvb with ⟨b₁, hb₁⟩ | ⟨D', hD', h'⟩
      · exact .inl ⟨.mk a₁ b₁, by simp [Pair.L.probe, ha₁, hb₁, Probe.seq2, Probe.map]⟩
      · refine .inr ⟨D', ?_, h'⟩
        simp only [Pair.L.probe]
        rw [children_seq2, ha₁]
        exact hD'
    · refine .inr ⟨D', ?_, h'⟩
      simp only [Pair.L.probe]
      rw [children_seq2]
      split
      · rename_i x hx; rw [hx] at hD'; simp [children] at hD'
      · exact hD'
  | @choice Γ i ars alts hi _ ih =>
    intro v hΓ hΓσ h
    have hdi := hi.defined hΓσ
    have hei := (canon_agree hm hdi).2
    simp only [Pair.L.sem] at h
    split at h
    · rename_i k hk
      simp only [choose] at hk
      split at hk
      · rename_i hars
        cases hk
        rcases hl : D.lookup (D.canon i) with _ | d
        · right
          refine ⟨(D.canon i, .ctor (σ i).index (σ i).arity) :: D, ?_, ?_, ?_⟩
          · simp only [Pair.L.probe, hl, children]
            simpa using mem_branchMaps ars 0 _ _ hars
          · exact wellScoped_add_ctor hD (Reach.scoped_canon hD rfl (hi.reach hΓ)) hl _ _
          · rw [sat_cons]
            refine ⟨?_, hs⟩
            simp only [Decision.holds]
            rw [hei]
            simp [GTerm.ctorIs]
        · cases d with
          | alias j => exact absurd hl (lookup_canon_ne_alias hD i j)
          | ctor k' a' =>
            have hk' := holds_ctor (hs _ (lookup_mem hl))
            simp only at hk'
            rw [hei] at hk'
            obtain ⟨hk1, hk2⟩ := hk'
            rw [hk1, hk2] at hars
            have hpick : (Decision.ctor k' a').pick ars = some k' := by
              simp [Decision.pick, hars]
            have hprobe : Pair.L.probe D (.choice i ars alts) = Pair.L.probe D (alts k') := by
              simp [Pair.L.probe, hl, hpick]
            rw [hprobe]
            rw [hk1] at h
            refine ih k' a' hars v (ScopeIn.cons_decided hΓ hl) ?_ h
            intro p b hpb
            rcases List.mem_cons.mp hpb with he | hpb
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact hk2
            · exact hΓσ _ _ hpb
      · cases hk
    · cases h
  | fail => intro _ _ _ h; cases h
  | @guard Γ g c x hg _ ih =>
    intro v hΓ hΓσ h
    simp only [Pair.L.sem] at h
    obtain ⟨hholds, hx⟩ := Constraint.gate_value h
    clear h
    · cases c with
      | atom _ => simp [Constraint.holds] at hholds
      | bind bs =>
        simp only [Constraint.holds, satB_iff] at hholds
        rcases checkConstraint_bind hD hc hs (hg.2 bs rfl D hD hΓ) hholds with
          hok | ⟨j, D', hmiss, hws, hsD'⟩
        · have hprobe : Pair.L.probe D (.guard g (.bind bs) x) = Pair.L.probe D x := by
            simp [Pair.L.probe, hok]
          rw [hprobe]; exact ih v hΓ hΓσ hx
        · right
          refine ⟨D', ?_, hws, hsD'⟩
          simp [Pair.L.probe, hmiss, children]
  | cut => intro _ _ _ h; cases h

/-- A value of a good tuple has an instance under the untyped model, through its
components. -/
theorem Pair.L.model_instance (hD : D.WellScoped) {Γ : Scope} {t : Pair.L α β}
    (ht : Pair.L.Good Γ t) : ScopeIn D Γ → ∀ {a : Pair.L α β}, Pair.L.probe D t = .value a →
      ∃ v, Pair.L.sem D.model a = .value v := by
  induction ht with
  | mk ha hb =>
    intro hΓ a h
    obtain ⟨a₁, b₁, h₁, h₂, rfl⟩ := Probe.seq2_value' h
    obtain ⟨v₁, hv₁⟩ := ScopedComplete.model_instance hD ha hΓ h₁
    obtain ⟨v₂, hv₂⟩ := ScopedComplete.model_instance hD hb hΓ h₂
    exact ⟨(v₁, v₂), by simp [Pair.L.sem, hv₁, hv₂, Sem.seq2, Sem.map]⟩
  | choice _ _ ih =>
    intro hΓ a h
    simp only [Pair.L.probe] at h
    split at h
    · cases h
    · rename_i d hl
      split at h
      · rename_i k hp
        cases d with
        | alias _ => simp [Decision.pick] at hp
        | ctor k' a' =>
          simp only [Decision.pick] at hp
          split at hp
          · rename_i hars
            cases hp
            exact ih k a' hars (ScopeIn.cons_decided hΓ hl) h
          · cases hp
      · cases h
  | fail => intro _ a h; simp [Pair.L.probe] at h
  | guard _ _ ih =>
    intro hΓ a h
    simp only [Pair.L.probe] at h
    split at h
    · exact ih hΓ h
    · cases h
    · cases h
    · cases h
  | cut => intro _ a h; simp [Pair.L.probe] at h

end Tuple

instance {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [ScopedComplete α α']
    [NonDet β] [Normalize β] [Semantics β β'] [ScopedComplete β β'] :
    ScopedComplete (Pair.L α β) (α' × β') where
  Good := Pair.L.Good
  Scoped := Pair.L.Scoped
  good_scoped h := h.scoped
  agree hm ht hΓ h := Pair.L.probe_agree hm ht _ hΓ h
  children_ws hD ht hΓ := Pair.L.children_wellScoped hD ht hΓ
  simulate hD hc hs ht hΓ hΓσ hv := Pair.L.simulate hD hc hs ht _ hΓ hΓσ hv
  model_instance hD ht hΓ h := Pair.L.model_instance hD ht hΓ h

/-! ## The classes of step R1's coverage theorem -/

section Instances

variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [ScopedComplete α α']
  [NonDet β] [Normalize β] [Semantics β β'] [ScopedComplete β β']

/-- **Z15.** S1 for tuples, at the top of a program. -/
instance : Agrees (Pair.L α β) (α' × β') where
  Scoped := Pair.L.Scoped []
  agree hD hc hs ht h :=
    Pair.L.probe_agree (hD.models hc hs) ht _ (ScopeSat.nil _) ((eval_value_iff' _ _ _).mp h)

/-- **Z15.** Search completeness for tuples (Y8). -/
instance : Completes (Pair.L α β) (α' × β') where
  Good := Pair.L.Good []
  good_scoped h := h.scoped
  children_ws ht hD := Pair.L.children_wellScoped hD ht (ScopeIn.nil _)
  simulate ht hD hc hs hv := Pair.L.simulate hD hc hs ht _ (ScopeIn.nil _) (ScopeSat.nil _) hv
  has_instance ht hD h :=
    let ⟨v, hv⟩ := Pair.L.model_instance hD ht (ScopeIn.nil _) h
    ⟨_, v, (model_spec hD).1, (model_spec hD).2, hv⟩

end Instances

/-! ## Monotone probes -/

section Lawful

variable {α β : Type} [NonDet α] [Normalize α] [ApproxOrder α] [LawfulProbe α]
  [NonDet β] [Normalize β] [ApproxOrder β] [LawfulProbe β]

theorem Pair.L.probe_approx (D : DecisionMap) {t t' : Pair.L α β} (h : Pair.L.Approx t t') :
    Pair.L.probe D t = .cut ∨ Pair.L.probe D t' = Pair.L.probe D t := by
  induction h with
  | cut t => exact .inl rfl
  | @mk a a' b b' ha hb =>
    simp only [Pair.L.probe]
    rcases LawfulProbe.probe_approx D ha with ha' | ha'
    · exact .inl (by rw [ha']; rfl)
    · rw [ha']
      cases hpa : Normalize.probe D a with
      | value x =>
        rcases LawfulProbe.probe_approx D hb with hb' | hb'
        · exact .inl (by simp [Probe.seq2, hb', Probe.map])
        · exact .inr (by rw [hb'])
      | _ => exact .inr rfl
  | @choice i ars alts alts' _ ih =>
    simp only [Pair.L.probe]
    split
    · exact .inr rfl
    · split
      · rename_i k _
        exact ih k
      · exact .inr rfl
  | fail => exact .inr rfl
  | hole i => exact .inr rfl
  | @guard g c x x' _ ih =>
    simp only [Pair.L.probe]
    split
    · exact ih
    · exact .inr rfl
    · exact .inr rfl
    · exact .inr rfl

/-- **Z15.** `probe` on pairs is monotone (theorem 3). -/
instance : LawfulProbe (Pair.L α β) := ⟨fun D _ _ h => Pair.L.probe_approx D h⟩

end Lawful

/-- info: 'KicsLean.Pair.L.simulate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pair.L.simulate

/-- info: 'KicsLean.Pair.L.probe_approx' depends on axioms: [propext] -/
#guard_msgs in #print axioms Pair.L.probe_approx

end KicsLean
