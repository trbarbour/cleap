import KicsLean.WellScoped
theorem CleapLibraryModule.KicsLean.Agreement.runtime : True := trivial

/-!
# KicsLean.Agreement: `eval` agrees with `sem` (step 2c, S1)

**S1.** If `eval D t = value a`, `σ` is coherent, `σ ⊨ D`, `D` is well-scoped and `t` is
scoped (G10), then `sem σ t = sem σ a`: the instance `a[σ]` exists exactly when `sem σ t`
is a value, and equals it.

The proof rests on one fact about canonical IDs (`canon_agree`): under a coherent `σ ⊨ D`
whose alias targets are defined, `σ (canon i) = σ i` for every defined `i`, at every fuel.
It needs neither acyclicity nor enough fuel, only that canonicalising an argument hole
`arg t i` happens under a decision of `i` with arity above `t` (`Defined`), which is what
G10 guarantees for terms and `ScopedIn` for alias targets.

A guard that `eval` passes has bindings that leave the map unchanged; then each binding
already holds under every `σ ⊨ D` (`addBinds_same_holds`).
-/

namespace KicsLean

open DecisionMap

/-- What agreement needs of a valuation and a map: coherence, satisfaction, and defined
alias targets (which `WellScoped` gives, `WellScoped.models`). -/
structure Models (σ : Valuation) (D : DecisionMap) : Prop where
  coherent : Coherent σ
  sat : σ ⊨ D
  targets : ∀ i j, (i, Decision.alias j) ∈ D → Defined σ j

theorem DecisionMap.WellScoped.models {D : DecisionMap} {σ : Valuation} (hD : D.WellScoped)
    (hc : Coherent σ) (hs : σ ⊨ D) : Models σ D :=
  ⟨hc, hs, fun i j hm => ScopedIn.defined hs (hD.targets i j hm)⟩

/-! ## Ground-term lemmas -/

theorem Coherent.getElem? {σ : Valuation} (hc : Coherent σ) {i : ID} {t : Nat}
    (h : t < (σ i).arity) : (σ i).args[t]? = some (σ (.arg t i)) := by
  rw [List.getElem?_eq_getElem h]
  exact congrArg some (hc i t h)

/-- Two IDs with the same constructor and pairwise equal arguments have equal terms. -/
theorem Coherent.eq_of_args {σ : Valuation} (hc : Coherent σ) {x y : ID}
    (hidx : (σ x).index = (σ y).index) (har : (σ x).arity = (σ y).arity)
    (hargs : ∀ t, t < (σ x).arity → σ (.arg t x) = σ (.arg t y)) : σ x = σ y := by
  have hx : ∀ t (h : t < (σ x).arity), (σ x).args[t]? = some (σ (.arg t x)) :=
    fun _ h => hc.getElem? h
  have hy : ∀ t (h : t < (σ y).arity), (σ y).args[t]? = some (σ (.arg t y)) :=
    fun _ h => hc.getElem? h
  revert hidx har hargs hx hy
  cases σ x with
  | app k as =>
    cases σ y with
    | app k' bs =>
      intro hidx har hargs hx hy
      simp only [GTerm.index_app, GTerm.arity_app, GTerm.args_app] at hidx har hargs hx hy
      subst hidx
      congr 1
      apply List.ext_getElem?
      intro t
      by_cases ht : t < as.length
      · rw [hx t ht, hy t (har ▸ ht), hargs t ht]
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt ht),
          List.getElem?_eq_none (har ▸ Nat.le_of_not_lt ht)]

theorem holds_ctor {σ : Valuation} {i : ID} {k a : Nat}
    (h : (Decision.ctor k a).holds σ i = true) : (σ i).index = k ∧ (σ i).arity = a := by
  simp only [Decision.holds] at h
  obtain ⟨as, he, hl⟩ := GTerm.ctorIs_iff.mp h
  rw [he]; exact ⟨rfl, hl⟩

theorem holds_ctor_of {σ : Valuation} {i : ID} {k a : Nat}
    (h₁ : (σ i).index = k) (h₂ : (σ i).arity = a) : (Decision.ctor k a).holds σ i = true := by
  simp only [Decision.holds]
  apply GTerm.ctorIs_iff.mpr
  cases hσ : σ i with
  | app k' as => rw [hσ] at h₁ h₂; exact ⟨as, by simp_all, by simpa using h₂⟩

/-! ## Canonical IDs agree with their originals -/

section Canon

variable {σ : Valuation} {D : DecisionMap}

theorem canonLook_agree (hm : Models σ D) {rec : ID → ID}
    (hrec : ∀ j, Defined σ j → Defined σ (rec j) ∧ σ (rec j) = σ j) {r : ID}
    (hr : Defined σ r) : Defined σ (D.canonLook rec r) ∧ σ (D.canonLook rec r) = σ r := by
  unfold canonLook
  split
  · rename_i j hl
    have hmem := lookup_mem hl
    have hj := hm.targets _ _ hmem
    have hh := hm.sat _ hmem
    simp only [Decision.holds, decide_eq_true_eq] at hh
    obtain ⟨h1, h2⟩ := hrec j hj
    exact ⟨h1, h2.trans hh.symm⟩
  · exact ⟨hr, rfl⟩

theorem canonStep_agree (hm : Models σ D) {rec : ID → ID}
    (hrec : ∀ j, Defined σ j → Defined σ (rec j) ∧ σ (rec j) = σ j) :
    ∀ i, Defined σ i → Defined σ (D.canonStep rec i) ∧ σ (D.canonStep rec i) = σ i
  | .prog p, h => canonLook_agree hm hrec h
  | .arg t i, ⟨hi, ht⟩ => by
    obtain ⟨hd, he⟩ := canonStep_agree hm hrec i hi
    have ht' : t < (σ (D.canonStep rec i)).arity := he ▸ ht
    have harg : σ (.arg t (D.canonStep rec i)) = σ (.arg t i) := by
      have h1 := hm.coherent.getElem? ht'
      have h2 := hm.coherent.getElem? ht
      rw [he, h2] at h1
      exact (Option.some.inj h1).symm
    obtain ⟨h3, h4⟩ := canonLook_agree hm hrec (r := .arg t (D.canonStep rec i)) ⟨hd, ht'⟩
    exact ⟨h3, h4.trans harg⟩

theorem canonF_agree (hm : Models σ D) :
    ∀ f i, Defined σ i → Defined σ (D.canonF f i) ∧ σ (D.canonF f i) = σ i
  | 0, _, h => ⟨h, rfl⟩
  | f + 1, i, h => canonStep_agree hm (canonF_agree hm f) i h

/-- **Canonical IDs agree with their originals.** -/
theorem canon_agree (hm : Models σ D) {i : ID} (h : Defined σ i) :
    Defined σ (D.canon i) ∧ σ (D.canon i) = σ i := by
  unfold canon
  split
  · exact canonF_agree hm _ i h
  · exact ⟨h, rfl⟩

end Canon

/-! ## Adding bindings only extends a map -/

/-- `D'` is `D` with entries added in front. -/
def Extends (D' D : DecisionMap) : Prop := ∃ e, D' = e ++ D

theorem Extends.refl (D : DecisionMap) : Extends D D := ⟨[], rfl⟩

theorem Extends.trans {D₁ D₂ D₃ : DecisionMap} (h₁ : Extends D₂ D₁) (h₂ : Extends D₃ D₂) :
    Extends D₃ D₁ := by
  obtain ⟨e₁, rfl⟩ := h₁; obtain ⟨e₂, rfl⟩ := h₂; exact ⟨e₂ ++ e₁, by simp⟩

theorem Extends.cons {D : DecisionMap} (x : ID × Decision) : Extends (x :: D) D := ⟨[x], rfl⟩

theorem Extends.length_le {D' D : DecisionMap} (h : Extends D' D) : D.length ≤ D'.length := by
  obtain ⟨e, rfl⟩ := h; simp

theorem Extends.eq_of_length {D' D : DecisionMap} (h : Extends D' D)
    (hl : D'.length = D.length) : D' = D := by
  obtain ⟨e, rfl⟩ := h
  cases e with
  | nil => rfl
  | cons x e => simp at hl; omega

theorem Extends.sat {D' D : DecisionMap} {σ : Valuation} (h : Extends D' D) (hs : σ ⊨ D') :
    σ ⊨ D := by
  obtain ⟨e, rfl⟩ := h; exact fun x hx => hs x (List.mem_append_right _ hx)

/-- A merge step only extends the map, if its recursive calls do. -/
theorem aliasArgs_extends {rec : DecisionMap → ID → ID → Option DecisionMap}
    (hrec : ∀ D i j D', rec D i j = some D' → Extends D' D) (ci cj : ID) :
    ∀ ts D D', aliasArgs rec ci cj ts D = some D' → Extends D' D
  | [], D, D', h => by simp only [aliasArgs, Option.some.injEq] at h; subst h; exact .refl _
  | t :: ts, D, D', h => by
    simp only [aliasArgs] at h
    split at h
    · rename_i D₁ h₁
      exact (hrec _ _ _ _ h₁).trans (aliasArgs_extends hrec ci cj ts D₁ D' h)
    · cases h

theorem addAliasF_extends : ∀ f D i j D', addAliasF f D i j = some D' → Extends D' D
  | 0, _, _, _, _, h => by simp [addAliasF] at h
  | f + 1, D, i, j, D', h => by
    simp only [addAliasF] at h
    split at h
    · cases h; exact .refl _
    · split at h
      · split at h
        · cases h
        · cases h; exact .cons _
      · split at h
        · cases h
        · cases h; exact .cons _
      · split at h
        · exact aliasArgs_extends (addAliasF_extends f) _ _ _ _ _ h
        · cases h
      · cases h

theorem addBind_extends {D D' : DecisionMap} {b : ID × Decision} (h : D.addBind b = some D') :
    Extends D' D := by
  obtain ⟨i, d⟩ := b
  cases d with
  | ctor k a =>
    simp only [addBind] at h
    split at h
    · cases h; exact .cons _
    · split at h
      · cases h; exact .refl _
      · cases h
    · cases h
  | alias j => exact addAliasF_extends _ _ _ _ _ h

theorem addBinds_extends : ∀ {D D' : DecisionMap} {bs : Binds}, D.addBinds bs = some D' →
    Extends D' D
  | _, _, [], h => by simp only [addBinds, Option.some.injEq] at h; subst h; exact .refl _
  | D, D', b :: bs, h => by
    simp only [addBinds] at h
    split at h
    · rename_i D₁ h₁
      exact (addBind_extends h₁).trans (addBinds_extends h)
    · cases h

/-! ## A guard that leaves the map unchanged holds -/

section Same

variable {σ : Valuation} {D : DecisionMap}

theorem aliasArgs_same {rec : DecisionMap → ID → ID → Option DecisionMap}
    (hrec : ∀ D i j D', rec D i j = some D' → Extends D' D) (ci cj : ID) :
    ∀ ts (D : DecisionMap), aliasArgs rec ci cj ts D = some D →
      ∀ t ∈ ts, rec D (.arg t ci) (.arg t cj) = some D
  | [], _, _, _, ht => by simp at ht
  | t :: ts, D, h, t', ht' => by
    simp only [aliasArgs] at h
    split at h
    · rename_i D₁ h₁
      have e1 := hrec _ _ _ _ h₁
      have e2 := aliasArgs_extends hrec ci cj ts D₁ D h
      have hD₁ : D₁ = D := e1.eq_of_length (Nat.le_antisymm e2.length_le e1.length_le)
      subst hD₁
      rcases List.mem_cons.mp ht' with rfl | ht'
      · exact h₁
      · exact aliasArgs_same hrec ci cj ts _ h t' ht'
    · cases h

theorem addAliasF_same (hm : Models σ D) :
    ∀ f i j, addAliasF f D i j = some D → Defined σ i → Defined σ j → σ i = σ j
  | 0, _, _, h, _, _ => by simp [addAliasF] at h
  | f + 1, i, j, h, hi, hj => by
    obtain ⟨hci, hei⟩ := canon_agree hm hi
    obtain ⟨hcj, hej⟩ := canon_agree hm hj
    simp only [addAliasF] at h
    split at h
    · rename_i heq
      rw [← hei, ← hej, heq]
    · split at h
      · split at h
        · cases h
        · have := congrArg List.length (Option.some.inj h)
          simp only [List.length_cons] at this; exfalso; omega
      · split at h
        · cases h
        · have := congrArg List.length (Option.some.inj h)
          simp only [List.length_cons] at this; exfalso; omega
      · rename_i k a k' a' hl hl'
        split at h
        · rename_i hka
          obtain ⟨rfl, rfl⟩ := hka
          have hai := holds_ctor (hm.sat _ (lookup_mem hl))
          have haj := holds_ctor (hm.sat _ (lookup_mem hl'))
          have hargs := aliasArgs_same (addAliasF_extends f) _ _ _ _ h
          rw [← hei, ← hej]
          apply hm.coherent.eq_of_args (hai.1.trans haj.1.symm) (hai.2.trans haj.2.symm)
          intro t ht
          refine addAliasF_same hm f _ _ (hargs t ?_) ⟨hci, ht⟩ ⟨hcj, ?_⟩
          · simp only [List.mem_range]; omega
          · omega
        · cases h
      · cases h

/-- A binding that leaves the map unchanged holds under every `σ ⊨ D`. -/
theorem addBind_same_holds (hm : Models σ D) {i : ID} {d : Decision}
    (h : D.addBind (i, d) = some D) (hi : Defined σ i)
    (hj : ∀ j, d = .alias j → Defined σ j) : d.holds σ i = true := by
  obtain ⟨_, hei⟩ := canon_agree hm hi
  cases d with
  | ctor k a =>
    simp only [addBind] at h
    split at h
    · have := congrArg List.length (Option.some.inj h)
      simp only [List.length_cons] at this; exfalso; omega
    · rename_i k' a' hl
      split at h
      · rename_i hka
        obtain ⟨rfl, rfl⟩ := hka
        show (σ i).ctorIs k a = true
        rw [← hei]
        exact hm.sat _ (lookup_mem hl)
      · cases h
    · cases h
  | alias j =>
    simp only [Decision.holds, decide_eq_true_eq]
    exact addAliasF_same hm _ i j h hi (hj j rfl)

theorem ScopeSat.extend {Γ : Scope} (hΓ : ScopeSat σ Γ) {b : ID × Decision}
    (hb : b.2.holds σ b.1 = true) : ScopeSat σ (Γ.extend b) := by
  obtain ⟨i, d⟩ := b
  cases d with
  | ctor k a =>
    intro i' a' hm
    rcases List.mem_cons.mp hm with he | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact (holds_ctor hb).2
    · exact hΓ _ _ hm
  | alias _ => exact hΓ

theorem InScope.defined {Γ : Scope} (hΓ : ScopeSat σ Γ) : ∀ {i : ID}, InScope Γ i → Defined σ i
  | .prog _, _ => trivial
  | .arg t i, ⟨hi, a, hm, ht⟩ => ⟨InScope.defined hΓ hi, by rw [hΓ _ _ hm]; exact ht⟩

/-- **A guard whose bindings leave the map unchanged holds.** -/
theorem addBinds_same_holds :
    ∀ (bs : Binds) (Γ : Scope) (D : DecisionMap), Models σ D → D.addBinds bs = some D →
      BindsScoped Γ bs → ScopeSat σ Γ → σ ⊨ bs
  | [], _, _, _, _, _, _ => fun _ h => by simp at h
  | (i, d) :: bs, Γ, D, hm, h, ⟨hi, hj, hbs⟩, hΓ => by
    simp only [addBinds] at h
    split at h
    · rename_i D₁ h₁
      have e1 := addBind_extends h₁
      have e2 := addBinds_extends h
      have hD₁ : D₁ = D := e1.eq_of_length (Nat.le_antisymm e2.length_le e1.length_le)
      subst hD₁
      have hb := addBind_same_holds hm h₁ (hi.defined hΓ) (fun j hd => (hj j hd).defined hΓ)
      have hrest := addBinds_same_holds bs _ _ hm h hbs (hΓ.extend hb)
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hb
      · exact hrest e he
    · cases h

/-- A guard that `checkConstraint` accepts holds. -/
theorem checkConstraint_ok_holds (hm : Models σ D) {c : Constraint} {Γ : Scope}
    (h : checkConstraint D c = .ok) (hc : c.Scoped Γ) (hΓ : ScopeSat σ Γ) :
    c.holds σ = true := by
  cases c with
  | bind bs =>
    simp only [checkConstraint] at h
    split at h
    · cases h
    · rename_i D' hD'
      have e := addBinds_extends hD'
      have hsame : D' = D := by
        split at h
        · rename_i hl; exact e.eq_of_length hl
        · split at h
          · cases h
          · have := e.length_le
            simp only [List.length_nil, Nat.le_zero] at this
            exact (List.eq_nil_of_length_eq_zero this).symm
      subst hsame
      simp only [Constraint.holds, satB_iff]
      exact addBinds_same_holds bs Γ _ hm hD' hc hΓ
  | atom _ => simp [checkConstraint] at h

end Same

/-! ## S1: agreement of `eval` and `sem` on `N.L` and `Bool.L` -/

section S1

variable {σ : Valuation} {D : DecisionMap}

theorem holds_ctor_eq {i : ID} {k a : Nat} (h : (Decision.ctor k a).holds σ i = true) :
    ∃ as, σ i = .app k as ∧ as.length = a := GTerm.ctorIs_iff.mp h

/-- The decided branch of a choice is the one `sem` follows. -/
theorem choose_of_pick (hm : Models σ D) {i : ID} {ars : List Nat} {d : Decision} {k : Nat}
    (hi : Defined σ i) (hl : D.lookup (D.canon i) = some d) (hp : d.pick ars = some k) :
    choose σ i ars = some k ∧ ∃ a, nth ars k = some a ∧ (σ i).arity = a := by
  obtain ⟨_, hei⟩ := canon_agree hm hi
  cases d with
  | alias _ => simp [Decision.pick] at hp
  | ctor k' a' =>
    simp only [Decision.pick] at hp
    split at hp
    · rename_i hars
      cases hp
      have := holds_ctor (hm.sat _ (lookup_mem hl))
      rw [hei] at this
      refine ⟨?_, a', hars, this.2⟩
      simp [choose, this.1, this.2, hars]
    · cases hp

theorem N.L.resolve_agree (hm : Models σ D) :
    ∀ f i a, Defined σ i → N.L.resolve D f i = .value a → N.L.sem σ (.hole i) = N.L.sem σ a
  | 0, _, _, _, h => by simp [N.L.resolve] at h
  | f + 1, i, a, hi, h => by
    obtain ⟨_, hei⟩ := canon_agree hm hi
    simp only [N.L.resolve] at h
    split at h
    · cases h; simp only [N.L.sem]; rw [hei]
    · rename_i hl
      cases h
      obtain ⟨as, he, hlen⟩ := holds_ctor_eq (hm.sat _ (lookup_mem hl))
      rw [hei] at he
      rw [List.length_eq_zero_iff] at hlen
      subst hlen
      simp [N.L.sem, he, N.L.decode, Sem.ofOption]
    · rename_i hl
      obtain ⟨as, he, hlen⟩ := holds_ctor_eq (hm.sat _ (lookup_mem hl))
      rw [hei] at he
      obtain ⟨g, rfl⟩ : ∃ g, as = [g] := by
        match as, hlen with
        | [g], _ => exact ⟨g, rfl⟩
      have hd : Defined σ (.arg 0 i) := ⟨hi, by rw [he]; simp⟩
      have hg : g = σ (.arg 0 i) := by
        have := hm.coherent.getElem? (i := i) (t := 0) (by rw [he]; simp)
        rw [he] at this
        simpa using this
      cases hr : N.L.resolve D f (i.child 0) with
      | value a' =>
        rw [hr] at h
        simp only [Probe.map, Probe.value.injEq] at h
        subst h
        have ih := N.L.resolve_agree hm f _ a' hd hr
        simp only [N.L.sem] at ih ⊢
        rw [← ih, he, ← hg]
        simp only [N.L.decode]
        cases N.L.decode g <;> rfl
      | _ => rw [hr] at h; cases h
    · cases h

/-- S1 on `N.L`, on probes. -/
theorem N.L.probe_agree (hm : Models σ D) {Γ : Scope} {t : N.L} (ht : N.L.Scoped Γ t) :
    ∀ a, ScopeSat σ Γ → N.L.probe D t = .value a → N.L.sem σ t = N.L.sem σ a := by
  induction ht with
  | zero => intro a _ h; cases h; rfl
  | succ _ ih =>
    intro a hΓ h
    simp only [N.L.probe] at h
    cases hx : N.L.probe D _ with
    | value a' =>
      rw [hx] at h; simp only [Probe.map, Probe.value.injEq] at h; subst h
      simp only [N.L.sem]; rw [ih a' hΓ hx]
    | _ => rw [hx] at h; cases h
  | @choice Γ i ars alts hi _ ih =>
    intro a hΓ h
    have hdi := hi.defined hΓ
    simp only [N.L.probe] at h
    split at h
    · cases h
    · rename_i d hl
      split at h
      · rename_i k hp
        obtain ⟨hch, a', hars, har⟩ := choose_of_pick hm hdi hl hp
        simp only [N.L.sem, hch]
        refine ih k a' hars a ?_ h
        intro j b hjb
        rcases List.mem_cons.mp hjb with he | hjb
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact har
        · exact hΓ _ _ hjb
      · cases h
  | fail => intro a _ h; cases h
  | hole hi =>
    intro a hΓ h
    exact N.L.resolve_agree hm _ _ a (hi.defined hΓ) h
  | guard hc _ ih =>
    intro a hΓ h
    simp only [N.L.probe] at h
    split at h
    · rename_i hok
      simp only [N.L.sem, Constraint.gate_eq_of_holds (checkConstraint_ok_holds hm hok hc hΓ)]
      exact ih a hΓ h
    · cases h
    · cases h
    · cases h
  | cut => intro a _ h; cases h

theorem Bool.L.resolve_agree (hm : Models σ D) {i : ID} {a : Bool.L} (hi : Defined σ i)
    (h : Bool.L.resolve D i = .value a) : Bool.L.sem σ (.hole i) = Bool.L.sem σ a := by
  obtain ⟨_, hei⟩ := canon_agree hm hi
  simp only [Bool.L.resolve] at h
  split at h
  · cases h; simp only [Bool.L.sem]; rw [hei]
  · rename_i hl
    cases h
    obtain ⟨as, he, hlen⟩ := holds_ctor_eq (hm.sat _ (lookup_mem hl))
    rw [hei] at he
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    simp [Bool.L.sem, he, Bool.L.decode, Sem.ofOption]
  · rename_i hl
    cases h
    obtain ⟨as, he, hlen⟩ := holds_ctor_eq (hm.sat _ (lookup_mem hl))
    rw [hei] at he
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    simp [Bool.L.sem, he, Bool.L.decode, Sem.ofOption]
  · cases h

/-- S1 on `Bool.L`, on probes. -/
theorem Bool.L.probe_agree (hm : Models σ D) {Γ : Scope} {t : Bool.L} (ht : Bool.L.Scoped Γ t) :
    ∀ a, ScopeSat σ Γ → Bool.L.probe D t = .value a → Bool.L.sem σ t = Bool.L.sem σ a := by
  induction ht with
  | false => intro a _ h; cases h; rfl
  | true => intro a _ h; cases h; rfl
  | @choice Γ i ars alts hi _ ih =>
    intro a hΓ h
    have hdi := hi.defined hΓ
    simp only [Bool.L.probe] at h
    split at h
    · cases h
    · rename_i d hl
      split at h
      · rename_i k hp
        obtain ⟨hch, a', hars, har⟩ := choose_of_pick hm hdi hl hp
        simp only [Bool.L.sem, hch]
        refine ih k a' hars a ?_ h
        intro j b hjb
        rcases List.mem_cons.mp hjb with he | hjb
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact har
        · exact hΓ _ _ hjb
      · cases h
  | fail => intro a _ h; cases h
  | hole hi =>
    intro a hΓ h
    exact Bool.L.resolve_agree hm (hi.defined hΓ) h
  | guard hc _ ih =>
    intro a hΓ h
    simp only [Bool.L.probe] at h
    split at h
    · rename_i hok
      simp only [Bool.L.sem, Constraint.gate_eq_of_holds (checkConstraint_ok_holds hm hok hc hΓ)]
      exact ih a hΓ h
    · cases h
    · cases h
    · cases h
  | cut => intro a _ h; cases h

theorem eval_value_iff' {α : Type} [Normalize α] (D : DecisionMap) (t a : α) :
    eval D t = .value a ↔ Normalize.probe D t = .value a := by
  unfold eval
  cases Normalize.probe D t <;> simp [Probe.toOutcome]

/-- **S1 (agreement), `N.L`.** If `eval D t = value a`, `D` is well-scoped, `σ` is coherent
and satisfies `D`, and `t` is scoped (G10), then `sem σ t = sem σ a`. -/
theorem N.L.agree {t a : N.L} (hD : D.WellScoped) (hc : Coherent σ) (hs : σ ⊨ D)
    (ht : N.L.Scoped [] t) (h : eval D t = .value a) : N.L.sem σ t = N.L.sem σ a :=
  N.L.probe_agree (hD.models hc hs) ht a (fun _ _ h => by simp at h)
    ((eval_value_iff' D t a).mp h)

/-- **S1 (agreement), `Bool.L`.** -/
theorem Bool.L.agree {t a : Bool.L} (hD : D.WellScoped) (hc : Coherent σ) (hs : σ ⊨ D)
    (ht : Bool.L.Scoped [] t) (h : eval D t = .value a) : Bool.L.sem σ t = Bool.L.sem σ a :=
  Bool.L.probe_agree (hD.models hc hs) ht a (fun _ _ h => by simp at h)
    ((eval_value_iff' D t a).mp h)

end S1

/-- Lifted types for which S1 is proved: a scope predicate on terms (G10, at the empty
scope) and agreement of `eval` with `sem` under it. -/
class Agrees (α : Type) (β : outParam Type) [Normalize α] [Semantics α β] where
  /-- G10 at the top of a program. -/
  Scoped : α → Prop
  /-- S1. -/
  agree : ∀ {D : DecisionMap} {σ : Valuation} {t a : α}, D.WellScoped → Coherent σ →
    (σ ⊨ D) → Scoped t → eval D t = .value a → Semantics.sem σ t = Semantics.sem σ a

instance : Agrees N.L Nat := ⟨N.L.Scoped [], N.L.agree⟩
instance : Agrees Bool.L Bool := ⟨Bool.L.Scoped [], Bool.L.agree⟩

end KicsLean
