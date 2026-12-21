import KicsLean.Unification
import KicsLean.Proofs
theorem CleapLibraryModule.KicsLean.Completeness.runtime : True := trivial

/-!
# KicsLean.Completeness: W3, C1 and theorem E (step 2c)

* **Good terms.** C1 and W3 need, beyond G10, that every guard's bindings are well-scoped
  (G9) for every well-scoped map that decides the guard's context (`GuardOK`). A term with
  this property is `Good`; good terms are scoped (`N.L.Good.scoped`).
* **The search along a valuation.** At a node `D` with `σ ⊨ D`, if `sem σ t` is a value,
  then `probe D t` is a value, or the node has a child `D'` that is well-scoped and
  satisfied by `σ` (`N.L.simulate`): at `need` the branch `σ` takes, at `assume` the map
  extended by the guard (U1, U2).
* **W2 for `resolve`**: `resolve_complete` shows the fuel `D.length + 1` suffices.
* **Breadth-first coverage.** A round that ends without a budget cut has visited every
  node reachable from the root within the budget, and recorded every value it met
  (`bfs_covers`).
* **W3** (`searchAt_wellScoped`): every reported map is well-scoped, for good programs.
* **C1** (`searchAt_complete`) and **E** (`theoremE`). Step 2c had the merge case of U1
  and U2 (`MergeSpec`) as a hypothesis; step 2d proved it (`mergeSpec`) and removed it.
  The remaining hypothesis, `Good`, is discharged for programs built from the lifted
  functions in `Goodness.lean` and `GoodPrograms.lean`; E for the list `Refining.search`
  reports is in `Accumulated.lean`.
-/

namespace KicsLean

open DecisionMap

/-! ## Good terms -/

/-- Every ID in the scope is decided in `D` with that arity. -/
def ScopeIn (D : DecisionMap) (Γ : Scope) : Prop :=
  ∀ p a, (p, a) ∈ Γ → ∃ k, D.decision p = some (.ctor k a)

theorem InScope.reach {D : DecisionMap} {Γ : Scope} (hΓ : ScopeIn D Γ) :
    ∀ {i : ID}, InScope Γ i → D.Reach [] i
  | .prog _, _ => trivial
  | .arg t p, ⟨hp, a, hm, ht⟩ => by
    obtain ⟨k, hk⟩ := hΓ p a hm
    exact ⟨InScope.reach hΓ hp, .inl ⟨k, a, hk, ht⟩⟩

/-- A guard's constraint is scoped (G10) and its bindings are well-scoped (G9) for every
well-scoped map that decides the context. -/
def GuardOK (Γ : Scope) (c : Constraint) : Prop :=
  c.Scoped Γ ∧ ∀ bs, c = .bind bs → ∀ D : DecisionMap, D.WellScoped → ScopeIn D Γ →
    D.BindsWS' bs

/-- Good `N.L` terms: `Scoped`, with `GuardOK` guards. -/
inductive N.L.Good : Scope → N.L → Prop
  | zero {Γ : Scope} : N.L.Good Γ .zero
  | succ {Γ : Scope} {x : N.L} : N.L.Good Γ x → N.L.Good Γ (.succ x)
  | choice {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → N.L} : InScope Γ i →
      (∀ k a, ars[k]? = some a → N.L.Good ((i, a) :: Γ) (alts k)) →
      N.L.Good Γ (.choice i ars alts)
  | fail {Γ : Scope} : N.L.Good Γ .fail
  | hole {Γ : Scope} {i : ID} : InScope Γ i → N.L.Good Γ (.hole i)
  | guard {Γ : Scope} {g : ID} {c : Constraint} {x : N.L} : GuardOK Γ c → N.L.Good Γ x →
      N.L.Good Γ (.guard g c x)
  | cut {Γ : Scope} : N.L.Good Γ .cut

theorem N.L.Good.scoped {Γ : Scope} {t : N.L} (h : N.L.Good Γ t) : N.L.Scoped Γ t := by
  induction h with
  | zero => exact .zero
  | succ _ ih => exact .succ ih
  | choice hi _ ih => exact .choice hi ih
  | fail => exact .fail
  | hole hi => exact .hole hi
  | guard hc _ ih => exact .guard hc.1 ih
  | cut => exact .cut

/-! ## The search along a valuation, on `N.L` -/

section Simulate

variable {D : DecisionMap} {σ : Valuation}

theorem N.L.decode_shape {g : GTerm} {v : Nat} (h : N.L.decode g = some v) :
    g = .app 0 [] ∨ ∃ g', g = .app 1 [g'] := by
  match g, h with
  | .app 0 [], _ => exact .inl rfl
  | .app 1 [g'], _ => exact .inr ⟨g', rfl⟩

/-- **W2 for `resolve`.** On a well-scoped map, a hole whose term under a model decodes
resolves to a value: the fuel `D.length + 1` never runs out. -/
theorem N.L.resolve_complete (hD : D.WellScoped) (hc : Coherent σ) (hs : σ ⊨ D)
    {r : ID → Nat} (hr : IsRank D r) (hb : ∀ i, r i ≤ D.length) :
    ∀ n i v, Defined σ i → r (D.canon i) < n → N.L.decode (σ i) = some v →
      ∃ a, N.L.resolve D n i = .value a
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, v, hi, hn, hv => by
    have hei := (canon_agree (hD.models hc hs) hi).2
    rcases hl : D.lookup (D.canon i) with _ | ⟨k, a⟩ | j
    · exact ⟨.hole (D.canon i), by simp [N.L.resolve, hl]⟩
    · have hk := holds_ctor (hs _ (lookup_mem hl))
      simp only at hk
      rw [hei] at hk
      rcases N.L.decode_shape hv with he | ⟨g, he⟩
      · rw [he] at hk; simp at hk; obtain ⟨rfl, rfl⟩ := hk
        exact ⟨.zero, by simp [N.L.resolve, hl]⟩
      · rw [he] at hk; simp at hk; obtain ⟨rfl, rfl⟩ := hk
        have hd : Defined σ (.arg 0 i) := ⟨hi, by rw [he]; simp⟩
        have hg : σ (.arg 0 i) = g := by
          have := hc.getElem? (i := i) (t := 0) (by rw [he]; simp)
          rw [he] at this; simpa using this.symm
        have hv' : ∃ v', N.L.decode g = some v' := by
          rw [he] at hv; simp only [N.L.decode] at hv
          cases h : N.L.decode g with
          | none => rw [h] at hv; cases hv
          | some v' => exact ⟨v', rfl⟩
        obtain ⟨v', hv'⟩ := hv'
        have hs' : D.ScopedIn (.arg 0 (D.canon i)) :=
          ⟨hD.keys _ (lookup_mem hl), 1, 1, lookup_mem hl, Nat.zero_lt_one⟩
        have h1 := (canon_scoped hD hr hb hs').2.2
        have h2 := hr.2 _ _ _ (lookup_mem hl) 0 Nat.zero_lt_one
        have hca := canon_arg_decided hD hl Nat.zero_lt_one
        obtain ⟨a', ha'⟩ := N.L.resolve_complete hD hc hs hr hb n (.arg 0 i) v' hd
          (by rw [hca]; omega) (by rw [hg]; exact hv')
        exact ⟨.succ a', by simp [N.L.resolve, hl, ID.child, ha', Probe.map]⟩
    · exact absurd hl (lookup_canon_ne_alias hD i j)

theorem mem_branchMaps {c : ID} {D : DecisionMap} :
    ∀ (ars : List Nat) (k₀ k a : Nat), ars[k]? = some a →
      ((c, Decision.ctor (k₀ + k) a) :: D) ∈ branchMaps c D k₀ ars
  | [], _, _, _, h => by simp at h
  | a' :: ars, k₀, 0, a, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; simp [branchMaps]
  | a' :: ars, k₀, k + 1, a, h => by
    simp only [List.getElem?_cons_succ] at h
    have := mem_branchMaps (c := c) (D := D) ars (k₀ + 1) k a h
    rw [show k₀ + 1 + k = k₀ + (k + 1) by omega] at this
    simp only [branchMaps, List.mem_cons]
    exact .inr this

/-- Branches of an undecided in-scope choice keep the map well-scoped. -/
theorem branchMaps_wellScoped (hD : D.WellScoped) {c : ID} (hc : D.ScopedIn c)
    (hcl : D.lookup c = none) : ∀ ars k₀, ∀ D' ∈ branchMaps c D k₀ ars, D'.WellScoped
  | [], _, _, h => by simp [branchMaps] at h
  | a :: ars, k₀, D', h => by
    simp only [branchMaps, List.mem_cons] at h
    rcases h with rfl | h
    · exact wellScoped_add_ctor hD hc hcl k₀ a
    · exact branchMaps_wellScoped hD hc hcl ars (k₀ + 1) D' h

/-- How a guard continues when its bindings are satisfiable. -/
theorem checkConstraint_bind (hD : D.WellScoped) (hc : Coherent σ)
    (hs : σ ⊨ D) {bs : Binds} (hbs : D.BindsWS' bs) (hsat : σ ⊨ bs) :
    checkConstraint D (.bind bs) = .ok ∨
      ∃ j D', checkConstraint D (.bind bs) = .missing j D' ∧ D'.WellScoped ∧ (σ ⊨ D') := by
  obtain ⟨D', hD'⟩ := (addBinds_spec bs D hD hbs).2 σ hc hs hsat
  have hws := addBinds_wellScoped hD hbs hD'
  have hsD' := (addBinds_sat_iff hD hbs hD' hc).mpr ⟨hs, hsat⟩
  simp only [checkConstraint, hD']
  split
  · exact .inl rfl
  · split
    · exact .inr ⟨_, _, rfl, hws, hsD'⟩
    · exact .inl rfl

/-- The guard of a good term, under a well-scoped map: `ok`, or `missing` with a
well-scoped extension. -/
theorem checkConstraint_ws (hD : D.WellScoped) {Γ : Scope} {c : Constraint}
    (hg : GuardOK Γ c) (hΓ : ScopeIn D Γ) {j : ID} {D' : DecisionMap}
    (h : checkConstraint D c = .missing j D') : D'.WellScoped := by
  cases c with
  | bind bs =>
    simp only [checkConstraint] at h
    split at h
    · cases h
    · rename_i D₁ h₁
      have hws := addBinds_wellScoped hD (hg.2 bs rfl D hD hΓ) h₁
      split at h
      · cases h
      · split at h
        · cases h; exact hws
        · cases h
  | atom _ => simp [checkConstraint] at h

/-- **The search along a valuation, one node, `N.L`.** -/
theorem N.L.simulate (hD : D.WellScoped) (hc : Coherent σ) (hs : σ ⊨ D)
    {Γ : Scope} {t : N.L} (ht : N.L.Good Γ t) :
    ∀ v, ScopeIn D Γ → ScopeSat σ Γ → N.L.sem σ t = .value v →
      (∃ a, N.L.probe D t = .value a) ∨
      ∃ D', D' ∈ children D (N.L.probe D t) ∧ D'.WellScoped ∧ (σ ⊨ D') := by
  obtain ⟨r₀, hr₀⟩ := hD.acyclic
  obtain ⟨r, hr, hb⟩ := exists_bounded_rank hr₀
  have hm := hD.models hc hs
  induction ht with
  | zero => intro _ _ _ _; exact .inl ⟨_, rfl⟩
  | succ _ ih =>
    intro v hΓ hΓσ h
    simp only [N.L.sem] at h
    cases hx : N.L.sem σ _ with
    | value v' =>
      rcases ih v' hΓ hΓσ hx with ⟨a, ha⟩ | ⟨D', hD', h'⟩
      · exact .inl ⟨.succ a, by simp [N.L.probe, ha, Probe.map]⟩
      · refine .inr ⟨D', ?_, h'⟩
        simp only [N.L.probe]
        cases hp : N.L.probe D _ <;> rw [hp] at hD' <;> simp_all [children, Probe.map]
    | _ => rw [hx] at h; cases h
  | @choice Γ i ars alts hi _ ih =>
    intro v hΓ hΓσ h
    have hdi := hi.defined hΓσ
    have hei := (canon_agree hm hdi).2
    simp only [N.L.sem] at h
    split at h
    · rename_i k hk
      simp only [choose] at hk
      split at hk
      · rename_i hars
        cases hk
        rcases hl : D.lookup (D.canon i) with _ | d
        · right
          refine ⟨(D.canon i, .ctor (σ i).index (σ i).arity) :: D, ?_, ?_, ?_⟩
          · simp only [N.L.probe, hl, children]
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
            have hprobe : N.L.probe D (.choice i ars alts) = N.L.probe D (alts k') := by
              simp [N.L.probe, hl, hpick]
            rw [hprobe]
            rw [hk1] at h
            refine ih k' a' hars v ?_ ?_ h
            · intro p b hpb
              rcases List.mem_cons.mp hpb with he | hpb
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact ⟨k', hl⟩
              · exact hΓ _ _ hpb
            · intro p b hpb
              rcases List.mem_cons.mp hpb with he | hpb
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact hk2
              · exact hΓσ _ _ hpb
      · cases hk
    · cases h
  | fail => intro _ _ _ h; cases h
  | @hole Γ i hi =>
    intro v hΓ hΓσ h
    simp only [N.L.sem] at h
    have hdv : N.L.decode (σ i) = some v := by
      cases hd : N.L.decode (σ i) with
      | none => rw [hd] at h; cases h
      | some v' => rw [hd] at h; cases h; rfl
    have hdi := hi.defined hΓσ
    have hsc := Reach.scoped_canon hD rfl (hi.reach hΓ)
    obtain ⟨a, ha⟩ := N.L.resolve_complete hD hc hs hr hb (D.length + 1) i v hdi
      (by have := hb (D.canon i); omega) hdv
    exact .inl ⟨a, by simpa [N.L.probe] using ha⟩
  | @guard Γ g c x hg _ ih =>
    intro v hΓ hΓσ h
    simp only [N.L.sem] at h
    obtain ⟨hholds, hx⟩ := Constraint.gate_value h
    clear h
    · cases c with
      | atom _ => simp [Constraint.holds] at hholds
      | bind bs =>
        simp only [Constraint.holds, satB_iff] at hholds
        rcases checkConstraint_bind hD hc hs (hg.2 bs rfl D hD hΓ) hholds with
          hok | ⟨j, D', hmiss, hws, hsD'⟩
        · have hprobe : N.L.probe D (.guard g (.bind bs) x) = N.L.probe D x := by
            simp [N.L.probe, hok]
          rw [hprobe]; exact ih v hΓ hΓσ hx
        · right
          refine ⟨D', ?_, hws, hsD'⟩
          simp [N.L.probe, hmiss, children]
  | cut => intro _ _ _ h; cases h

theorem children_map {α β : Type} {D : DecisionMap} (f : α → β) (p : Probe α) :
    children D (p.map f) = children D p := by
  cases p <;> rfl

/-- `resolve` never asks for a decision: it has no children. -/
theorem N.L.resolve_children {D : DecisionMap} :
    ∀ f i, children D (N.L.resolve D f i) = []
  | 0, _ => rfl
  | f + 1, i => by
    simp only [N.L.resolve]
    split
    · rfl
    · rfl
    · have := N.L.resolve_children (D := D) f (i.child 0)
      cases hp : N.L.resolve D f (i.child 0) <;> rw [hp] at this <;>
        simp_all [Probe.map, children]
    · rfl

/-- **W3, one node, `N.L`.** The children of a well-scoped node are well-scoped. -/
theorem N.L.children_wellScoped (hD : D.WellScoped) {Γ : Scope} {t : N.L}
    (ht : N.L.Good Γ t) : ScopeIn D Γ → ∀ D' ∈ children D (N.L.probe D t), D'.WellScoped := by
  induction ht with
  | zero => intro _ _ h; simp [N.L.probe, children] at h
  | succ _ ih =>
    intro hΓ D' h
    simp only [N.L.probe] at h
    rw [children_map] at h
    exact ih hΓ D' h
  | @choice Γ i ars alts hi _ ih =>
    intro hΓ D' h
    simp only [N.L.probe] at h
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
            refine ih k a' hars ?_ D' h
            intro p b hpb
            rcases List.mem_cons.mp hpb with he | hpb
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact ⟨k, hl⟩
            · exact hΓ _ _ hpb
          · cases hp
      · simp [children] at h
  | fail => intro _ _ h; simp [N.L.probe, children] at h
  | hole =>
    intro _ D' h
    simp only [N.L.probe] at h
    exact absurd (N.L.resolve_children _ _ ▸ h) (List.not_mem_nil)
  | @guard Γ g c x hg _ ih =>
    intro hΓ D' h
    simp only [N.L.probe] at h
    split at h
    · exact ih hΓ D' h
    · simp [children] at h
    · simp [children] at h
    · rename_i j D₁ hmiss
      simp only [children, List.mem_singleton] at h
      subst h
      exact checkConstraint_ws hD hg hΓ hmiss
  | cut => intro _ _ h; simp [N.L.probe, children] at h

/-! ### The same on `Bool.L` -/

/-- Good `Bool.L` terms: `Scoped`, with `GuardOK` guards. -/
inductive Bool.L.Good : Scope → Bool.L → Prop
  | false {Γ : Scope} : Bool.L.Good Γ .false
  | true {Γ : Scope} : Bool.L.Good Γ .true
  | choice {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → Bool.L} : InScope Γ i →
      (∀ k a, ars[k]? = some a → Bool.L.Good ((i, a) :: Γ) (alts k)) →
      Bool.L.Good Γ (.choice i ars alts)
  | fail {Γ : Scope} : Bool.L.Good Γ .fail
  | hole {Γ : Scope} {i : ID} : InScope Γ i → Bool.L.Good Γ (.hole i)
  | guard {Γ : Scope} {g : ID} {c : Constraint} {x : Bool.L} : GuardOK Γ c →
      Bool.L.Good Γ x → Bool.L.Good Γ (.guard g c x)
  | cut {Γ : Scope} : Bool.L.Good Γ .cut

theorem Bool.L.Good.scoped {Γ : Scope} {t : Bool.L} (h : Bool.L.Good Γ t) :
    Bool.L.Scoped Γ t := by
  induction h with
  | false => exact .false
  | true => exact .true
  | choice hi _ ih => exact .choice hi ih
  | fail => exact .fail
  | hole hi => exact .hole hi
  | guard hc _ ih => exact .guard hc.1 ih
  | cut => exact .cut

/-- `resolve` on `Bool.L` gives a value at a hole whose term decodes. -/
theorem Bool.L.resolve_complete (hD : D.WellScoped) (hc : Coherent σ) (hs : σ ⊨ D)
    {i : ID} {v : Bool} (hi : Defined σ i) (hv : Bool.L.decode (σ i) = some v) :
    ∃ a, Bool.L.resolve D i = .value a := by
  have hei := (canon_agree (hD.models hc hs) hi).2
  rcases hl : D.lookup (D.canon i) with _ | ⟨k, a⟩ | j
  · exact ⟨.hole (D.canon i), by simp [Bool.L.resolve, hl]⟩
  · have hk := holds_ctor (hs _ (lookup_mem hl))
    simp only at hk
    rw [hei] at hk
    match he : σ i, hv with
    | .app 0 [], _ =>
      rw [he] at hk; simp at hk; obtain ⟨rfl, rfl⟩ := hk
      exact ⟨.false, by simp [Bool.L.resolve, hl]⟩
    | .app 1 [], _ =>
      rw [he] at hk; simp at hk; obtain ⟨rfl, rfl⟩ := hk
      exact ⟨.true, by simp [Bool.L.resolve, hl]⟩
  · exact absurd hl (lookup_canon_ne_alias hD i j)

theorem Bool.L.resolve_children {D : DecisionMap} (i : ID) :
    children D (Bool.L.resolve D i) = [] := by
  simp only [Bool.L.resolve]
  split <;> rfl

/-- **The search along a valuation, one node, `Bool.L`.** -/
theorem Bool.L.simulate (hD : D.WellScoped) (hc : Coherent σ) (hs : σ ⊨ D)
    {Γ : Scope} {t : Bool.L} (ht : Bool.L.Good Γ t) :
    ∀ v, ScopeIn D Γ → ScopeSat σ Γ → Bool.L.sem σ t = .value v →
      (∃ a, Bool.L.probe D t = .value a) ∨
      ∃ D', D' ∈ children D (Bool.L.probe D t) ∧ D'.WellScoped ∧ (σ ⊨ D') := by
  have hm := hD.models hc hs
  induction ht with
  | false => intro _ _ _ _; exact .inl ⟨_, rfl⟩
  | true => intro _ _ _ _; exact .inl ⟨_, rfl⟩
  | @choice Γ i ars alts hi _ ih =>
    intro v hΓ hΓσ h
    have hdi := hi.defined hΓσ
    have hei := (canon_agree hm hdi).2
    simp only [Bool.L.sem] at h
    split at h
    · rename_i k hk
      simp only [choose] at hk
      split at hk
      · rename_i hars
        cases hk
        rcases hl : D.lookup (D.canon i) with _ | d
        · right
          refine ⟨(D.canon i, .ctor (σ i).index (σ i).arity) :: D, ?_, ?_, ?_⟩
          · simp only [Bool.L.probe, hl, children]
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
            have hprobe : Bool.L.probe D (.choice i ars alts) = Bool.L.probe D (alts k') := by
              simp [Bool.L.probe, hl, hpick]
            rw [hprobe]
            rw [hk1] at h
            refine ih k' a' hars v ?_ ?_ h
            · intro p b hpb
              rcases List.mem_cons.mp hpb with he | hpb
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact ⟨k', hl⟩
              · exact hΓ _ _ hpb
            · intro p b hpb
              rcases List.mem_cons.mp hpb with he | hpb
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact hk2
              · exact hΓσ _ _ hpb
      · cases hk
    · cases h
  | fail => intro _ _ _ h; cases h
  | @hole Γ i hi =>
    intro v hΓ hΓσ h
    simp only [Bool.L.sem] at h
    have hdv : Bool.L.decode (σ i) = some v := by
      cases hd : Bool.L.decode (σ i) with
      | none => rw [hd] at h; cases h
      | some v' => rw [hd] at h; cases h; rfl
    obtain ⟨a, ha⟩ := Bool.L.resolve_complete hD hc hs (hi.defined hΓσ) hdv
    exact .inl ⟨a, by simpa [Bool.L.probe] using ha⟩
  | @guard Γ g c x hg _ ih =>
    intro v hΓ hΓσ h
    simp only [Bool.L.sem] at h
    obtain ⟨hholds, hx⟩ := Constraint.gate_value h
    clear h
    · cases c with
      | atom _ => simp [Constraint.holds] at hholds
      | bind bs =>
        simp only [Constraint.holds, satB_iff] at hholds
        rcases checkConstraint_bind hD hc hs (hg.2 bs rfl D hD hΓ) hholds with
          hok | ⟨j, D', hmiss, hws, hsD'⟩
        · have hprobe : Bool.L.probe D (.guard g (.bind bs) x) = Bool.L.probe D x := by
            simp [Bool.L.probe, hok]
          rw [hprobe]; exact ih v hΓ hΓσ hx
        · right
          refine ⟨D', ?_, hws, hsD'⟩
          simp [Bool.L.probe, hmiss, children]
  | cut => intro _ _ _ h; cases h

/-- **W3, one node, `Bool.L`.** -/
theorem Bool.L.children_wellScoped (hD : D.WellScoped) {Γ : Scope}
    {t : Bool.L} (ht : Bool.L.Good Γ t) :
    ScopeIn D Γ → ∀ D' ∈ children D (Bool.L.probe D t), D'.WellScoped := by
  induction ht with
  | false => intro _ _ h; simp [Bool.L.probe, children] at h
  | true => intro _ _ h; simp [Bool.L.probe, children] at h
  | @choice Γ i ars alts hi _ ih =>
    intro hΓ D' h
    simp only [Bool.L.probe] at h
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
            refine ih k a' hars ?_ D' h
            intro p b hpb
            rcases List.mem_cons.mp hpb with he | hpb
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact ⟨k, hl⟩
            · exact hΓ _ _ hpb
          · cases hp
      · simp [children] at h
  | fail => intro _ _ h; simp [Bool.L.probe, children] at h
  | hole =>
    intro _ D' h
    simp only [Bool.L.probe] at h
    exact absurd (Bool.L.resolve_children _ ▸ h) (List.not_mem_nil)
  | @guard Γ g c x hg _ ih =>
    intro hΓ D' h
    simp only [Bool.L.probe] at h
    split at h
    · exact ih hΓ D' h
    · simp [children] at h
    · simp [children] at h
    · rename_i j D₁ hmiss
      simp only [children, List.mem_singleton] at h
      subst h
      exact checkConstraint_ws hD hg hΓ hmiss
  | cut => intro _ _ h; simp [Bool.L.probe, children] at h

end Simulate



/-! ### G10 is preserved by narrowing

Narrowing a hole in scope gives a choice whose branches are good when the continuation
keeps goodness under the extended scope: the argument holes it introduces are in scope
under the branch's decision. -/

theorem InScope.cons {Γ : Scope} (e : ID × Nat) : ∀ {i : ID}, InScope Γ i → InScope (e :: Γ) i
  | .prog _, _ => trivial
  | .arg _ _, ⟨hp, a, hm, ht⟩ => ⟨InScope.cons e hp, a, List.mem_cons_of_mem _ hm, ht⟩

theorem N.L.narrow_good {Γ : Scope} {i : ID} (hi : InScope Γ i) {k : N.L → N.L}
    (hk : ∀ a x, N.L.Good ((i, a) :: Γ) x → N.L.Good ((i, a) :: Γ) (k x)) :
    N.L.Good Γ (N.L.narrow i k) := by
  refine .choice hi fun q a h => ?_
  match q, h with
  | 0, h => cases h; exact hk _ _ .zero
  | 1, h =>
    cases h
    exact hk _ _ (.succ (.hole ⟨InScope.cons _ hi, 1, List.mem_cons_self, Nat.zero_lt_one⟩))

theorem Bool.L.narrow_good {Γ : Scope} {i : ID} (hi : InScope Γ i) {k : Bool.L → Bool.L}
    (hk : ∀ a x, Bool.L.Good ((i, a) :: Γ) x → Bool.L.Good ((i, a) :: Γ) (k x)) :
    Bool.L.Good Γ (Bool.L.narrow i k) := by
  refine .choice hi fun q a h => ?_
  match q, h with
  | 0, h => cases h; exact hk _ _ .false
  | 1, h => cases h; exact hk _ _ .true

/-! ## Normal forms and S3

A value `probe` returns has only constructors and holes at undecided in-scope IDs. The
model of the map (U3) gives each such hole constructor 0, which decodes, so every value
has an instance under the model. -/

section NormalForm

variable {D : DecisionMap}

/-- Normal forms of `N.L` under `D`. -/
inductive N.L.NF (D : DecisionMap) : N.L → Prop
  | zero : N.L.NF D .zero
  | succ {x : N.L} : N.L.NF D x → N.L.NF D (.succ x)
  | hole {c : ID} : D.ScopedIn c → D.lookup c = none → N.L.NF D (.hole c)

/-- Normal forms of `Bool.L` under `D`. -/
inductive Bool.L.NF (D : DecisionMap) : Bool.L → Prop
  | false : Bool.L.NF D .false
  | true : Bool.L.NF D .true
  | hole {c : ID} : D.ScopedIn c → D.lookup c = none → Bool.L.NF D (.hole c)

theorem N.L.resolve_nf (hD : D.WellScoped) :
    ∀ f i {a : N.L}, D.ScopedIn (D.canon i) → N.L.resolve D f i = .value a → N.L.NF D a
  | 0, _, _, _, h => by simp [N.L.resolve] at h
  | f + 1, i, a, hs, h => by
    obtain ⟨r₀, hr₀⟩ := hD.acyclic
    obtain ⟨r, hr, hb⟩ := exists_bounded_rank hr₀
    rcases hl : D.lookup (D.canon i) with _ | ⟨k, a'⟩ | j
    · simp [N.L.resolve, hl] at h; subst h; exact .hole hs hl
    · simp only [N.L.resolve] at h
      split at h
      · rename_i hx; rw [hl] at hx; cases hx
      · cases h; exact .zero
      · rename_i hx
        rw [hl] at hx; cases hx
        cases hp : N.L.resolve D f (i.child 0) with
        | value a'' =>
          rw [hp] at h; simp [Probe.map] at h; subst h
          refine .succ (N.L.resolve_nf hD f (i.child 0) ?_ hp)
          have hs' : D.ScopedIn (.arg 0 (D.canon i)) :=
            ⟨hD.keys _ (lookup_mem hl), 1, 1, lookup_mem hl, Nat.zero_lt_one⟩
          simp only [ID.child]
          rw [canon_arg_decided hD hl Nat.zero_lt_one]
          exact (canon_scoped hD hr hb hs').1
        | _ => rw [hp] at h; simp [Probe.map] at h
      · cases h
    · exact absurd hl (lookup_canon_ne_alias hD i j)

theorem N.L.probe_nf (hD : D.WellScoped) {Γ : Scope} {t : N.L} (ht : N.L.Good Γ t) :
    ScopeIn D Γ → ∀ {a : N.L}, N.L.probe D t = .value a → N.L.NF D a := by
  induction ht with
  | zero => intro _ a h; simp [N.L.probe] at h; subst h; exact .zero
  | succ _ ih =>
    intro hΓ a h
    simp only [N.L.probe] at h
    cases hp : N.L.probe D _ with
    | value a' => rw [hp] at h; simp [Probe.map] at h; subst h; exact .succ (ih hΓ hp)
    | _ => rw [hp] at h; simp [Probe.map] at h
  | @choice Γ i ars alts hi _ ih =>
    intro hΓ a h
    simp only [N.L.probe] at h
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
            refine ih k a' hars ?_ h
            intro p b hpb
            rcases List.mem_cons.mp hpb with he | hpb
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact ⟨k, hl⟩
            · exact hΓ _ _ hpb
          · cases hp
      · cases h
  | fail => intro _ _ h; simp [N.L.probe] at h
  | @hole Γ i hi =>
    intro hΓ a h
    simp only [N.L.probe] at h
    exact N.L.resolve_nf hD _ i (Reach.scoped_canon hD rfl (hi.reach hΓ)) h
  | @guard Γ g c x hg _ ih =>
    intro hΓ a h
    simp only [N.L.probe] at h
    split at h
    · exact ih hΓ h
    · cases h
    · cases h
    · cases h
  | cut => intro _ _ h; simp [N.L.probe] at h

theorem Bool.L.probe_nf (hD : D.WellScoped) {Γ : Scope} {t : Bool.L} (ht : Bool.L.Good Γ t) :
    ScopeIn D Γ → ∀ {a : Bool.L}, Bool.L.probe D t = .value a → Bool.L.NF D a := by
  induction ht with
  | false => intro _ a h; simp [Bool.L.probe] at h; subst h; exact .false
  | true => intro _ a h; simp [Bool.L.probe] at h; subst h; exact .true
  | @choice Γ i ars alts hi _ ih =>
    intro hΓ a h
    simp only [Bool.L.probe] at h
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
            refine ih k a' hars ?_ h
            intro p b hpb
            rcases List.mem_cons.mp hpb with he | hpb
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact ⟨k, hl⟩
            · exact hΓ _ _ hpb
          · cases hp
      · cases h
  | fail => intro _ _ h; simp [Bool.L.probe] at h
  | @hole Γ i hi =>
    intro hΓ a h
    simp only [Bool.L.probe, Bool.L.resolve] at h
    have hs := Reach.scoped_canon hD rfl (hi.reach hΓ)
    split at h
    · rename_i hl; cases h; exact .hole hs hl
    · cases h; exact .false
    · cases h; exact .true
    · cases h
  | @guard Γ g c x hg _ ih =>
    intro hΓ a h
    simp only [Bool.L.probe] at h
    split at h
    · exact ih hΓ h
    · cases h
    · cases h
    · cases h
  | cut => intro _ _ h; simp [Bool.L.probe] at h

theorem N.L.nf_instance (hD : D.WellScoped) {a : N.L} (h : N.L.NF D a) :
    ∃ v, N.L.sem D.model a = .value v := by
  induction h with
  | zero => exact ⟨0, rfl⟩
  | succ _ ih => obtain ⟨v, hv⟩ := ih; exact ⟨v + 1, by simp [N.L.sem, hv, Sem.map]⟩
  | hole hs hl =>
    exact ⟨0, by simp [N.L.sem, model_undecided hD hs hl, N.L.decode, Sem.ofOption]⟩

theorem Bool.L.nf_instance (hD : D.WellScoped) {a : Bool.L} (h : Bool.L.NF D a) :
    ∃ v, Bool.L.sem D.model a = .value v := by
  cases h with
  | false => exact ⟨_, rfl⟩
  | true => exact ⟨_, rfl⟩
  | hole hs hl =>
    exact ⟨Bool.false, by simp [Bool.L.sem, model_undecided hD hs hl, Bool.L.decode,
      Sem.ofOption]⟩

end NormalForm

/-! ## Types with a complete search

What C1 and W3 need of a lifted type, per node. Instances: `N.L` and `Bool.L`. -/

/-- A lifted type whose good terms the search covers. -/
class Completes (α : Type) (β : outParam Type) [Normalize α] [Semantics α β] [Agrees α β]
    where
  /-- G10 plus G9 for guards, at the top of a program. -/
  Good : α → Prop
  /-- Good terms satisfy S1's hypothesis. -/
  good_scoped : ∀ {t : α}, Good t → Agrees.Scoped t
  /-- W3, one node. -/
  children_ws : ∀ {D : DecisionMap} {t : α}, Good t → D.WellScoped →
    ∀ D' ∈ children D (Normalize.probe D t), D'.WellScoped
  /-- The search along a valuation, one node. -/
  simulate : ∀ {D : DecisionMap} {σ : Valuation} {t : α} {v : β}, Good t →
    D.WellScoped → Coherent σ → (σ ⊨ D) → Semantics.sem σ t = .value v →
    (∃ a, Normalize.probe D t = .value a) ∨
    ∃ D', D' ∈ children D (Normalize.probe D t) ∧ D'.WellScoped ∧ (σ ⊨ D')
  /-- A value of a good term under a well-scoped map has an instance (S3, one node). -/
  has_instance : ∀ {D : DecisionMap} {t a : α}, Good t → D.WellScoped →
    Normalize.probe D t = .value a → ∃ (σ : Valuation) (v : β), Coherent σ ∧ (σ ⊨ D) ∧
      Instance σ a v

theorem ScopeIn.nil (D : DecisionMap) : ScopeIn D [] := fun _ _ h => by cases h

theorem ScopeSat.nil (σ : Valuation) : ScopeSat σ [] := fun _ _ h => by cases h

instance : Completes N.L Nat where
  Good := N.L.Good []
  good_scoped h := h.scoped
  children_ws ht hD := N.L.children_wellScoped hD ht (ScopeIn.nil _)
  simulate ht hD hc hs hv :=
    N.L.simulate hD hc hs ht _ (ScopeIn.nil _) (ScopeSat.nil _) hv
  has_instance ht hD h :=
    let ⟨v, hv⟩ := N.L.nf_instance hD (N.L.probe_nf hD ht (ScopeIn.nil _) h)
    ⟨_, v, (model_spec hD).1, (model_spec hD).2, hv⟩

instance : Completes Bool.L Bool where
  Good := Bool.L.Good []
  good_scoped h := h.scoped
  children_ws ht hD := Bool.L.children_wellScoped hD ht (ScopeIn.nil _)
  simulate ht hD hc hs hv :=
    Bool.L.simulate hD hc hs ht _ (ScopeIn.nil _) (ScopeSat.nil _) hv
  has_instance ht hD h :=
    let ⟨v, hv⟩ := Bool.L.nf_instance hD (Bool.L.probe_nf hD ht (ScopeIn.nil _) h)
    ⟨_, v, (model_spec hD).1, (model_spec hD).2, hv⟩

/-- The root of every search is well-scoped. -/
theorem DecisionMap.wellScoped_nil : DecisionMap.WellScoped [] where
  nodup := List.nodup_nil
  keys := fun _ h => by simp at h
  targets := fun _ _ h => by simp at h
  acyclic := ⟨fun _ => 0, fun _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩

/-! ## Breadth-first coverage -/

section Coverage

variable {α : Type} [Normalize α]

theorem visit_answers_mono (t : α) (D : DecisionMap) (r : Result α) {x : Answer α}
    (h : x ∈ r.answers) : x ∈ (visit t D r).2.answers := by
  simp only [visit]
  cases Normalize.probe D t <;> simp [record, h]

theorem visit_value (t : α) (D : DecisionMap) (r : Result α) {a : α}
    (h : Normalize.probe D t = .value a) : ⟨a, D⟩ ∈ (visit t D r).2.answers := by
  simp [visit, h, record]

theorem visit_answer (t : α) (D : DecisionMap) (r : Result α) {x : Answer α}
    (h : x ∈ (visit t D r).2.answers) :
    x ∈ r.answers ∨ (x.map = D ∧ Normalize.probe D t = .value x.value) := by
  simp only [visit] at h
  generalize hp : Normalize.probe D t = p at h
  cases p <;> simp only [record, List.mem_cons] at h
  case value v =>
    rcases h with rfl | h
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl h
  all_goals exact .inl h

theorem bfs_answers_mono (t : α) :
    ∀ (b : Nat) (front back : List DecisionMap) (r : Result α) {x : Answer α},
      x ∈ r.answers → x ∈ (bfs t b front back r).answers := by
  intro b
  induction b with
  | zero => intro front back r x h; cases front <;> cases back <;> simpa [bfs] using h
  | succ b ih =>
    intro front back r x h
    cases front with
    | cons D front => exact ih _ _ _ (visit_answers_mono t D r h)
    | nil =>
      simp only [bfs]
      split
      · exact h
      · exact ih _ _ _ (visit_answers_mono t _ r h)

/-- **Coverage.** Let `I` be an invariant of nodes such that every node with `I` has a
value or a child with `I`. If `bfs` ends without a budget cut, every queued node with `I`
leads to a recorded answer whose map has `I`. -/
theorem bfs_covers (t : α) (I : DecisionMap → Prop)
    (hstep : ∀ D, I D → (∃ a, Normalize.probe D t = .value a) ∨
      ∃ D' ∈ children D (Normalize.probe D t), I D') :
    ∀ (b : Nat) (front back : List DecisionMap) (r : Result α),
      (bfs t b front back r).flags.budgetCut = false →
      ∀ D ∈ front ++ back.reverse, I D →
        ∃ x ∈ (bfs t b front back r).answers, I x.map ∧
          Normalize.probe x.map t = .value x.value := by
  /- One visit: the visited node is answered now or has a child in the new queue; every
  other queued node stays queued. -/
  have hone : ∀ (b : Nat) (D₀ : DecisionMap) (rest : List DecisionMap) (back : List DecisionMap)
      (r : Result α),
      (∀ (front' back' : List DecisionMap) (r' : Result α),
        (bfs t b front' back' r').flags.budgetCut = false →
        ∀ D ∈ front' ++ back'.reverse, I D →
          ∃ x ∈ (bfs t b front' back' r').answers, I x.map ∧
            Normalize.probe x.map t = .value x.value) →
      (bfs t b rest ((visit t D₀ r).1.reverse ++ back) (visit t D₀ r).2).flags.budgetCut =
        false →
      ∀ D ∈ D₀ :: (rest ++ back.reverse), I D →
        ∃ x ∈ (bfs t b rest ((visit t D₀ r).1.reverse ++ back) (visit t D₀ r).2).answers,
          I x.map ∧ Normalize.probe x.map t = .value x.value := by
    intro b D₀ rest back r ih hcut D hD hI
    rcases List.mem_cons.mp hD with rfl | hD
    · rcases hstep D hI with ⟨a, ha⟩ | ⟨D', hD', hI'⟩
      · exact ⟨⟨a, D⟩, bfs_answers_mono t _ _ _ _ (visit_value t D r ha), hI, ha⟩
      · exact ih _ _ _ hcut D' (by simp [visit, hD']) hI'
    · exact ih _ _ _ hcut D (by simp only [List.reverse_append, List.reverse_reverse,
        List.mem_append] at hD ⊢; rcases hD with h | h <;> simp [h]) hI
  intro b
  induction b with
  | zero =>
    intro front back r hcut D hD _
    cases front <;> cases back <;> simp_all [bfs]
  | succ b ih =>
    intro front back r hcut D hD hI
    cases front with
    | cons D₀ front =>
      exact hone b D₀ front back r ih hcut D (by simpa using hD) hI
    | nil =>
      simp only [List.nil_append] at hD
      rcases hbr : back.reverse with _ | ⟨D₀, front⟩
      · rw [hbr] at hD; cases hD
      · rw [hbr] at hD
        simp only [bfs, hbr] at hcut ⊢
        have := hone b D₀ front [] r ih (by simpa using hcut) D (by simpa using hD) hI
        simp only [List.append_nil] at this
        exact this

/-- The maps of recorded answers keep any property that the queue keeps. -/
theorem bfs_answers_inv (t : α) (I : DecisionMap → Prop)
    (hch : ∀ D, I D → ∀ D' ∈ children D (Normalize.probe D t), I D') :
    ∀ (b : Nat) (front back : List DecisionMap) (r : Result α),
      (∀ D ∈ front ++ back.reverse, I D) → (∀ x ∈ r.answers, I x.map) →
      ∀ x ∈ (bfs t b front back r).answers, I x.map := by
  have hvis : ∀ (D : DecisionMap) (r : Result α), I D → (∀ x ∈ r.answers, I x.map) →
      ∀ x ∈ (visit t D r).2.answers, I x.map := by
    intro D r hD hr x hx
    rcases visit_answer t D r hx with h | ⟨h, _⟩
    · exact hr x h
    · rw [h]; exact hD
  intro b
  induction b with
  | zero => intro front back r _ hr; cases front <;> cases back <;> simpa [bfs] using hr
  | succ b ih =>
    intro front back r hq hr
    cases front with
    | cons D front =>
      refine ih _ _ _ ?_ (hvis D r (hq D (by simp)) hr)
      intro D' hD'
      simp only [List.reverse_append, List.reverse_reverse, List.mem_append] at hD'
      rcases hD' with h | h | h
      · exact hq D' (by simp [h])
      · exact hq D' (by simp [h])
      · exact hch D (hq D (by simp)) D' (by simpa [visit] using h)
    | nil =>
      simp only [bfs]
      split
      · exact hr
      · rename_i D front hbr
        have hq' : ∀ D' ∈ D :: front, I D' := fun D' h => hq D' (by simp [hbr, h])
        refine ih _ _ _ ?_ (hvis D r (hq' D (by simp)) hr)
        intro D' hD'
        simp only [List.reverse_reverse, List.mem_append] at hD'
        rcases hD' with h | h
        · exact hq' D' (by simp [h])
        · exact hch D (hq' D (by simp)) D' (by simpa [visit] using h)

end Coverage

/-! ## W3, C1 and E -/

section Rounds

variable {α β : Type} [Normalize α] [Semantics α β] [Agrees α β] [Completes α β]

/-- **W3.** Every map a round of a good program reports is well-scoped. -/
theorem searchAt_wellScoped (P : Program α) (n budget : Nat)
    (hG : Completes.Good (P n Supply.root)) :
    ∀ a ∈ (searchAt P n budget).answers, a.map.WellScoped := by
  intro a ha
  simp only [searchAt, List.mem_reverse] at ha
  exact bfs_answers_inv _ DecisionMap.WellScoped
    (fun _ hD => Completes.children_ws hG hD) _ _ _ _
    (by simp [DecisionMap.wellScoped_nil]) (fun _ h => by simp at h) a ha

/-- S2 with its map hypothesis discharged by W3: every instance of an answer a round of a
good program reports is an answer of the program. -/
theorem searchAt_answers_good (P : Program α) (n budget : Nat)
    (hG : Completes.Good (P n Supply.root)) :
    ∀ a ∈ (searchAt P n budget).answers, ∀ (σ : Valuation) (v : β), Coherent σ →
      (σ ⊨ a.map) → Instance σ a.value v → answersRaw P v :=
  fun a ha => searchAt_answers P n budget (Completes.good_scoped hG) a ha
    (searchAt_wellScoped P n budget hG a ha)

/-- **S3 (soundness, part two).** Every answer a round of a good program reports has an
instance: a coherent `σ ⊨ D` and a `v` with `v = a[σ]`, which is then an answer of the
program (S2). -/
theorem searchAt_has_instance (P : Program α) (n budget : Nat)
    (hG : Completes.Good (P n Supply.root)) :
    ∀ a ∈ (searchAt P n budget).answers, ∃ (σ : Valuation) (v : β), Coherent σ ∧
      (σ ⊨ a.map) ∧ Instance σ a.value v ∧ answersRaw P v := by
  intro a ha
  have he := searchAt_sound P n budget a ha
  have hp : Normalize.probe a.map (P n Supply.root) = .value a.value := by
    simp only [eval] at he
    cases hq : Normalize.probe a.map (P n Supply.root) <;> rw [hq] at he <;>
      simp_all [Probe.toOutcome]
  have hws := searchAt_wellScoped P n budget hG a ha
  obtain ⟨σ, v, hc, hs, hv⟩ := Completes.has_instance hG hws hp
  exact ⟨σ, v, hc, hs, hv, searchAt_answers_good P n budget hG a ha σ v hc hs hv⟩

/-- **C1 (per-round completeness).** If round `n` of a good program is exhaustive, every
coherent `σ` and `v` with `sem σ (P n s₀) = value v` have a reported answer `(a, D)` with
`σ ⊨ D` and `v = a[σ]`. Only the absence of a budget cut is used. -/
theorem searchAt_complete (P : Program α) (n budget : Nat)
    (hG : Completes.Good (P n Supply.root))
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
      rcases Completes.simulate hG hD hc hs hv with h | ⟨D', h1, h2, h3⟩
      · exact .inl h
      · exact .inr ⟨D', h1, h2, h3⟩)
    budget [[]] [] _ hcut [] (by simp)
    ⟨DecisionMap.wellScoped_nil, fun _ h => by cases h⟩
  refine ⟨x, by simpa [searchAt] using hx, hsx, ?_⟩
  have he : eval x.map (P n Supply.root) = .value x.value := by
    simp [eval, hpx, Probe.toOutcome]
  have := Agrees.agree hws hc hsx (Completes.good_scoped hG) he
  unfold Instance; rw [← this]; exact hv

/-- **Theorem E (exhaustiveness).** For a refining good program, if round `n` is
exhaustive, then for every `m ≥ n`, every coherent `σ` and `v` with
`sem σ (P m s₀) = value v` have an answer `(a, D)` reported by round `n` with `σ ⊨ D` and
`v = a[σ]`. -/
theorem theoremE [ApproxOrder α] [LawfulProbe α] (P : Refining α)
    {n m : Nat} (budget : Nat) (hnm : n ≤ m) (hG : Completes.Good (P.run m Supply.root))
    (hex : (searchAt P.run n budget).flags.exhaustive = true)
    (σ : Valuation) (v : β) (hc : Coherent σ)
    (hv : Semantics.sem σ (P.run m Supply.root) = .value v) :
    ∃ a ∈ (searchAt P.run n budget).answers, (σ ⊨ a.map) ∧ Instance σ a.value v := by
  have hnc : (searchAt P.run n budget).flags.narrowingCut = false := by
    simp only [Flags.exhaustive, Bool.and_eq_true, Bool.not_eq_true'] at hex
    exact hex.1.1
  have hs := Refining.searchAt_stable P budget hnm hnc
  rw [← hs] at hex ⊢
  exact searchAt_complete P.run m budget hG hex σ v hc hv

end Rounds

/-! ## An instance

The hypotheses of C1 hold for a concrete program, so the theorem is not vacuous there. -/

theorem coin_good (s : Supply) : N.L.Good [] (coin s) := by
  refine .choice trivial fun k a h => ?_
  match k, h with
  | 0, _ => exact .zero
  | 1, _ => exact .succ .zero

/-- C1 for `coin`: every value of `coin` under a coherent valuation is an instance of a
reported answer of an exhaustive round. -/
theorem coin_complete (σ : Valuation) (v : Nat) (hc : Coherent σ)
    (hv : N.L.sem σ (coin Supply.root) = .value v) :
    ∃ a ∈ (searchAt (fun _ s => coin s) 0 10).answers, (σ ⊨ a.map) ∧ Instance σ a.value v :=
  searchAt_complete (fun _ s => coin s) 0 10 (coin_good _) (by decide +kernel) σ v hc hv

end KicsLean
