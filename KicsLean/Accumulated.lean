import KicsLean.Completeness
theorem CleapLibraryModule.KicsLean.Accumulated.runtime : True := trivial

/-!
# KicsLean.Accumulated: theorem E for the list the iterative search reports (step 2d)

`Refining.search` reports the union of its rounds' answers, each decision path once
(`sameAs` on maps), and stops after the first exhaustive round. Theorem E (step 2c) is
stated for the answers of that round. This module lifts it to the reported list
(doc/TASK-2d.md, H5), along the chain of REVIEW-2C-3X 2.6:

* **D1** (`sameAs_mem`, `sameAs_sat`, `sameAs_lookup`): `sameAs` maps have the same
  entries, so the same satisfying valuations; on well-scoped maps, the same lookups.
* **D2** (`N.L.eval_sameAs`, `Bool.L.eval_sameAs`): maps with the same lookups, length and
  aliases give the same evaluation results.
* **D3** (`Refining.probe_value_mono`): refinement keeps a value found at a lower fuel.
* **D4** (`suppressed_covers`): an answer suppressed because an earlier round reported
  the same decision path is covered by that earlier answer.
* **E2** (`Refining.search_complete`).

The proof of D4 needs only D1's statement about satisfaction, D3, and S1: the earlier
answer's map evaluates the later program to the earlier value (D3), and S1 turns that
into the instance. D2 is proved as the brief asks, but E2 does not need it.
-/

namespace KicsLean

open DecisionMap

/-! ## D1: `sameAs` maps -/

namespace DecisionMap

theorem sameAs_mem {D D' : DecisionMap} (h : D.sameAs D' = true) (e : ID × Decision) :
    e ∈ D ↔ e ∈ D' := by
  simp only [sameAs, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact ⟨fun he => h.1.2 e he, fun he => h.2 e he⟩

theorem sameAs_length {D D' : DecisionMap} (h : D.sameAs D' = true) : D.length = D'.length := by
  simp only [sameAs, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

theorem sameAs_symm {D D' : DecisionMap} (h : D.sameAs D' = true) : D'.sameAs D = true := by
  simp only [sameAs, Bool.and_eq_true, beq_iff_eq] at h ⊢
  exact ⟨⟨h.1.1.symm, h.2⟩, h.1.2⟩

/-- **D1, satisfaction.** `sameAs` maps are satisfied by the same valuations. -/
theorem sameAs_sat {D D' : DecisionMap} (h : D.sameAs D' = true) (σ : Valuation) :
    (σ ⊨ D) ↔ (σ ⊨ D') :=
  ⟨fun hs e he => hs e ((sameAs_mem h e).mpr he), fun hs e he => hs e ((sameAs_mem h e).mp he)⟩

/-- **D1, lookups.** On well-scoped maps, `sameAs` implies equal lookups. -/
theorem sameAs_lookup {D D' : DecisionMap} (hD : D.WellScoped) (hD' : D'.WellScoped)
    (h : D.sameAs D' = true) (i : ID) : D.lookup i = D'.lookup i := by
  rcases h₁ : D.lookup i with _ | d
  · rcases h₂ : D'.lookup i with _ | d'
    · rfl
    · have := lookup_of_mem hD.nodup ((sameAs_mem h _).mpr (lookup_mem h₂))
      rw [h₁] at this; cases this
  · exact (lookup_of_mem hD'.nodup ((sameAs_mem h _).mp (lookup_mem h₁))).symm

/-- **D1, aliases.** `sameAs` maps hold an alias together. -/
theorem sameAs_hasAlias {D D' : DecisionMap} (h : D.sameAs D' = true) :
    D.hasAlias = D'.hasAlias := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasAlias, List.any_eq_true]
  exact ⟨fun ⟨e, he, ha⟩ => ⟨e, (sameAs_mem h e).mp he, ha⟩,
    fun ⟨e, he, ha⟩ => ⟨e, (sameAs_mem h e).mpr he, ha⟩⟩

end DecisionMap

/-! ## D2: maps with the same lookups evaluate alike

`probe` reads a map only through its lookups, its length (fuel) and whether it holds an
alias (`canon`'s shortcut), and extends it only by putting entries in front. Two maps
that agree on these three (`SameLook`) therefore extend alike (the same entries in front,
`addAliasF_congr`) and evaluate alike (`N.L.probe_congr`), up to the maps carried by
`assume`, which `eval` forgets. -/

namespace DecisionMap

/-- Two maps that `probe` cannot tell apart. -/
structure SameLook (D D' : DecisionMap) : Prop where
  length : D.length = D'.length
  hasAlias : D.hasAlias = D'.hasAlias
  lookup : ∀ i, D.lookup i = D'.lookup i

/-- **D1**, as `SameLook`: on well-scoped maps, `sameAs` maps cannot be told apart. -/
theorem sameAs_sameLook {D D' : DecisionMap} (hD : D.WellScoped) (hD' : D'.WellScoped)
    (h : D.sameAs D' = true) : SameLook D D' :=
  ⟨sameAs_length h, sameAs_hasAlias h, sameAs_lookup hD hD' h⟩

theorem lookup_append (E D : DecisionMap) (i : ID) :
    (E ++ D).lookup i = match E.lookup i with
      | some d => some d
      | none => D.lookup i := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨j, d⟩ := e
    simp only [lookup, List.cons_append, List.lookup] at ih ⊢
    split <;> simp_all

theorem SameLook.append {D D' : DecisionMap} (h : SameLook D D') (E : DecisionMap) :
    SameLook (E ++ D) (E ++ D') :=
  ⟨by simp [h.length], by
      have := h.hasAlias
      simp only [DecisionMap.hasAlias] at this ⊢
      rw [List.any_append, List.any_append, this],
    fun i => by rw [lookup_append, lookup_append, h.lookup]⟩

variable {D D' : DecisionMap}

theorem SameLook.canonF (h : SameLook D D') : ∀ f i, D.canonF f i = D'.canonF f i := by
  intro f
  induction f with
  | zero => intro i; rfl
  | succ f ih =>
    intro i
    show D.canonStep (D.canonF f) i = D'.canonStep (D'.canonF f) i
    induction i with
    | prog p => simp only [canonStep, canonLook, h.lookup, ih]
    | arg t i ihi =>
      show D.canonLook (D.canonF f) (.arg t (D.canonStep (D.canonF f) i)) =
        D'.canonLook (D'.canonF f) (.arg t (D'.canonStep (D'.canonF f) i))
      rw [ihi]
      simp only [canonLook, h.lookup, ih]

theorem SameLook.canon (h : SameLook D D') (i : ID) : D.canon i = D'.canon i := by
  simp only [DecisionMap.canon, h.hasAlias, h.length, h.canonF]

theorem SameLook.occursF (h : SameLook D D') (c : ID) :
    ∀ f j, D.occursF c f j = D'.occursF c f j := by
  intro f
  induction f with
  | zero => intro _; rfl
  | succ f ih =>
    intro j
    simp only [DecisionMap.occursF, h.canon, h.lookup, ih]

theorem SameLook.occurs (h : SameLook D D') (c j : ID) : D.occurs c j = D'.occurs c j := by
  simp only [DecisionMap.occurs, h.length, h.occursF]

/-- Extending two `SameLook` maps alike: both fail, or both put the same entries in
front. -/
def ExtAlike (D D' : DecisionMap) (o o' : Option DecisionMap) : Prop :=
  (o = none ∧ o' = none) ∨ ∃ E, o = some (E ++ D) ∧ o' = some (E ++ D')

theorem aliasArgs_congr {rec : DecisionMap → ID → ID → Option DecisionMap}
    (hrec : ∀ D D' i j, SameLook D D' → ExtAlike D D' (rec D i j) (rec D' i j)) (ci cj : ID) :
    ∀ ts D D', SameLook D D' →
      ExtAlike D D' (aliasArgs rec ci cj ts D) (aliasArgs rec ci cj ts D')
  | [], D, D', _ => .inr ⟨[], rfl, rfl⟩
  | t :: ts, D, D', h => by
    simp only [aliasArgs]
    rcases hrec D D' (ci.child t) (cj.child t) h with ⟨h1, h2⟩ | ⟨E, h1, h2⟩
    · rw [h1, h2]; exact .inl ⟨rfl, rfl⟩
    · rw [h1, h2]
      simp only
      rcases aliasArgs_congr hrec ci cj ts _ _ (h.append E) with ⟨h3, h4⟩ | ⟨E', h3, h4⟩
      · rw [h3, h4]; exact .inl ⟨rfl, rfl⟩
      · rw [h3, h4]; exact .inr ⟨E' ++ E, by simp, by simp⟩

theorem addAliasF_congr : ∀ f D D' i j, SameLook D D' →
    ExtAlike D D' (addAliasF f D i j) (addAliasF f D' i j)
  | 0, _, _, _, _, _ => .inl ⟨rfl, rfl⟩
  | f + 1, D, D', i, j, h => by
    rw [addAliasF_succ, addAliasF_succ]
    simp only [h.canon, h.lookup, h.occurs]
    split
    · exact .inr ⟨[], rfl, rfl⟩
    · split
      · split
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨[_], rfl, rfl⟩
      · split
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨[_], rfl, rfl⟩
      · split
        · exact aliasArgs_congr (fun D D' i j h => addAliasF_congr f D D' i j h) _ _ _ _ _ h
        · exact .inl ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩

theorem addBind_congr (h : SameLook D D') (b : ID × Decision) :
    ExtAlike D D' (D.addBind b) (D'.addBind b) := by
  obtain ⟨i, d⟩ := b
  cases d with
  | ctor k a =>
    simp only [addBind, h.canon, h.lookup]
    split
    · exact .inr ⟨[_], rfl, rfl⟩
    · split
      · exact .inr ⟨[], rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  | alias j =>
    simp only [addBind, h.length]
    exact addAliasF_congr _ _ _ _ _ h

theorem addBinds_congr : ∀ (bs : Binds) {D D' : DecisionMap}, SameLook D D' →
    ExtAlike D D' (D.addBinds bs) (D'.addBinds bs)
  | [], _, _, _ => .inr ⟨[], rfl, rfl⟩
  | b :: bs, D, D', h => by
    simp only [addBinds]
    rcases addBind_congr h b with ⟨h1, h2⟩ | ⟨E, h1, h2⟩
    · rw [h1, h2]; exact .inl ⟨rfl, rfl⟩
    · rw [h1, h2]
      simp only
      rcases addBinds_congr bs (h.append E) with ⟨h3, h4⟩ | ⟨E', h3, h4⟩
      · rw [h3, h4]; exact .inl ⟨rfl, rfl⟩
      · rw [h3, h4]; exact .inr ⟨E' ++ E, by simp, by simp⟩

end DecisionMap

/-- Two checks that agree except in the map `missing` carries. -/
def Check.Alike : Check → Check → Prop
  | .ok, .ok => True
  | .bad, .bad => True
  | .atom, .atom => True
  | .missing i _, .missing i' _ => i = i'
  | _, _ => False

theorem checkConstraint_congr {D D' : DecisionMap} (h : SameLook D D') (c : Constraint) :
    (checkConstraint D c).Alike (checkConstraint D' c) := by
  cases c with
  | atom _ => trivial
  | bind bs =>
    simp only [checkConstraint]
    rcases addBinds_congr bs h with ⟨h1, h2⟩ | ⟨E, h1, h2⟩
    · rw [h1, h2]; trivial
    · rw [h1, h2]
      simp only [List.length_append, h.length]
      cases E with
      | nil => simp [Check.Alike]
      | cons e E =>
        have : ¬ (E.length + 1 + D'.length = D'.length) := by omega
        simp only [List.length_cons, this, ↓reduceIte, List.cons_append, Check.Alike]

/-- Two probes that agree except in the map `assume` carries. -/
theorem Probe.toOutcome_map_congr {α β : Type} (f : α → β) {p p' : Probe α}
    (h : p.toOutcome = p'.toOutcome) : (p.map f).toOutcome = (p'.map f).toOutcome := by
  cases p <;> cases p' <;> simp_all [Probe.map, Probe.toOutcome]

namespace N.L

theorem resolve_congr {D D' : DecisionMap} (h : SameLook D D') :
    ∀ f i, N.L.resolve D f i = N.L.resolve D' f i
  | 0, _ => rfl
  | f + 1, i => by simp only [N.L.resolve, h.canon, h.lookup, resolve_congr h f]

theorem probe_congr {D D' : DecisionMap} (h : SameLook D D') :
    ∀ t : N.L, (N.L.probe D t).toOutcome = (N.L.probe D' t).toOutcome
  | .zero => rfl
  | .succ x => by
    simp only [N.L.probe]; exact Probe.toOutcome_map_congr _ (probe_congr h x)
  | .choice i ars alts => by
    simp only [N.L.probe, h.canon, h.lookup]
    split
    · rfl
    · split
      · exact probe_congr h _
      · rfl
  | .fail => rfl
  | .hole i => by simp only [N.L.probe, h.length, resolve_congr h]
  | .guard _ c x => by
    simp only [N.L.probe]
    have := checkConstraint_congr h c
    revert this
    cases checkConstraint D c <;> cases checkConstraint D' c <;>
      simp only [Check.Alike, imp_self, false_implies]
    · exact fun _ => probe_congr h x
    · intro he; subst he; rfl
  | .cut => rfl

/-- **D2 on `N.L`.** Well-scoped `sameAs` maps give the same evaluation results. -/
theorem eval_sameAs {D D' : DecisionMap} (hD : D.WellScoped) (hD' : D'.WellScoped)
    (h : D.sameAs D' = true) (t : N.L) : eval D t = eval D' t :=
  probe_congr (sameAs_sameLook hD hD' h) t

end N.L

namespace Bool.L

theorem resolve_congr {D D' : DecisionMap} (h : SameLook D D') (i : ID) :
    Bool.L.resolve D i = Bool.L.resolve D' i := by
  simp only [Bool.L.resolve, h.canon, h.lookup]

theorem probe_congr {D D' : DecisionMap} (h : SameLook D D') :
    ∀ t : Bool.L, (Bool.L.probe D t).toOutcome = (Bool.L.probe D' t).toOutcome
  | .false => rfl
  | .true => rfl
  | .choice i ars alts => by
    simp only [Bool.L.probe, h.canon, h.lookup]
    split
    · rfl
    · split
      · exact probe_congr h _
      · rfl
  | .fail => rfl
  | .hole i => by simp only [Bool.L.probe, resolve_congr h]
  | .guard _ c x => by
    simp only [Bool.L.probe]
    have := checkConstraint_congr h c
    revert this
    cases checkConstraint D c <;> cases checkConstraint D' c <;>
      simp only [Check.Alike, imp_self, false_implies]
    · exact fun _ => probe_congr h x
    · intro he; subst he; rfl
  | .cut => rfl

/-- **D2 on `Bool.L`.** -/
theorem eval_sameAs {D D' : DecisionMap} (hD : D.WellScoped) (hD' : D'.WellScoped)
    (h : D.sameAs D' = Bool.true) (t : Bool.L) : eval D t = eval D' t :=
  probe_congr (sameAs_sameLook hD hD' h) t

end Bool.L

/-! ## D3: refinement keeps a value -/

section Rounds

variable {α β : Type} [Normalize α] [Semantics α β] [Agrees α β] [Completes α β]
  [ApproxOrder α] [LawfulProbe α]

/-- **D3.** For a refining program, a value `probe` finds at fuel `n` under a map is found,
unchanged, at every fuel `m ≥ n` under the same map. -/
theorem Refining.probe_value_mono (P : Refining α) {n m : Nat} (h : n ≤ m) (s : Supply)
    (D : DecisionMap) {a : α} (hv : Normalize.probe D (P.run n s) = .value a) :
    Normalize.probe D (P.run m s) = .value a := by
  rcases LawfulProbe.probe_approx D (P.refines s h) with hc | he
  · rw [hv] at hc; cases hc
  · rw [he, hv]

omit [ApproxOrder α] [LawfulProbe α] in
theorem probe_of_eval {D : DecisionMap} {t a : α} (h : eval D t = .value a) :
    Normalize.probe D t = .value a := by
  simp only [eval] at h
  cases hq : Normalize.probe D t <;> rw [hq] at h <;> simp_all [Probe.toOutcome]

/-- An answer of an earlier round of a good refining program covers every valuation that
satisfies its map and gives the program, at any later fuel, a value. -/
theorem earlier_answer_covers (P : Refining α) (hG : ∀ n, Completes.Good (P.run n Supply.root))
    {n m budget : Nat} (hnm : n ≤ m) {b : Answer α} (hb : b ∈ (searchAt P.run n budget).answers)
    {σ : Valuation} (hc : Coherent σ) (hs : σ ⊨ b.map) {v : β}
    (hv : Semantics.sem σ (P.run m Supply.root) = .value v) : Instance σ b.value v := by
  have hp := probe_of_eval (searchAt_sound P.run n budget b hb)
  have hpm := Refining.probe_value_mono P hnm Supply.root b.map hp
  have he : eval b.map (P.run m Supply.root) = .value b.value := by
    simp [eval, hpm, Probe.toOutcome]
  have hws := searchAt_wellScoped P.run n budget (hG n) b hb
  have := Agrees.agree hws hc hs (Completes.good_scoped (hG m)) he
  unfold Instance; rw [← this]; exact hv

/-- **D4.** Suppressing a later answer `a` because an earlier round reported `b` with a
`sameAs` map preserves coverage: whatever `a` covers, `b` covers. -/
theorem suppressed_covers (P : Refining α) (hG : ∀ n, Completes.Good (P.run n Supply.root))
    {n m budget : Nat} (hnm : n ≤ m) {a b : Answer α}
    (hb : b ∈ (searchAt P.run n budget).answers) (hab : a.map.sameAs b.map = true)
    {σ : Valuation} (hc : Coherent σ) (hs : σ ⊨ a.map) {v : β}
    (hv : Semantics.sem σ (P.run m Supply.root) = .value v) :
    (σ ⊨ b.map) ∧ Instance σ b.value v := by
  have hsb := (sameAs_sat hab σ).mp hs
  exact ⟨hsb, earlier_answer_covers P hG hnm hb hc hsb hv⟩

/-! ## E2 -/

/-- Every reported answer comes from a round at fuel at most `n`. -/
def FromRounds (P : Program α) (budget n : Nat) (acc : SearchResult α) : Prop :=
  ∀ b ∈ acc.answers, ∃ n', n' ≤ n ∧ b ∈ (searchAt P n' budget).answers

omit [ApproxOrder α] [LawfulProbe α] in
theorem FromRounds.mono {P : Program α} {budget n m : Nat} {acc : SearchResult α}
    (h : FromRounds P budget n acc) (hnm : n ≤ m) : FromRounds P budget m acc :=
  fun b hb => let ⟨n', h1, h2⟩ := h b hb; ⟨n', Nat.le_trans h1 hnm, h2⟩

omit [ApproxOrder α] [LawfulProbe α] in
/-- What the early-stopping search leaves when its flags say exhaustive: the round `n` it
stopped at was exhaustive, every answer of that round has a reported answer with a
`sameAs` map, and every reported answer comes from a round at fuel at most `n`. -/
theorem searchRounds_stop (P : Program α) (budget : Nat) :
    ∀ (ns : List Nat) (acc : SearchResult α), ns ≠ [] → (∀ n ∈ ns, FromRounds P budget n acc) →
      ns.Pairwise (· ≤ ·) → (searchRounds true P budget ns acc).flags.exhaustive = true →
      ∃ n ∈ ns, (searchAt P n budget).flags.exhaustive = true ∧
        (∀ a ∈ (searchAt P n budget).answers, ∃ b ∈ (searchRounds true P budget ns acc).answers,
          a.map.sameAs b.map = true) ∧
        FromRounds P budget n (searchRounds true P budget ns acc) := by
  intro ns
  induction ns with
  | nil => intro _ h; exact absurd rfl h
  | cons n ns ih =>
    intro acc _ hfr hp hex
    rw [List.pairwise_cons] at hp
    let r := searchAt P n budget
    let new := r.answers.filter (fun a => !(acc.answers.any (fun b => a.map.sameAs b.map)))
    let acc' : SearchResult α :=
      ⟨acc.answers ++ new, r.flags, acc.perRound ++ [(n, r.nodes, new.length)]⟩
    have hstep : searchRounds true P budget (n :: ns) acc =
        if r.flags.exhaustive then acc' else searchRounds true P budget ns acc' := by
      simp only [searchRounds, Bool.true_and]; rfl
    have hfr' : FromRounds P budget n acc' := by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hfr n List.mem_cons_self b hb
      · exact ⟨n, Nat.le_refl _, (List.mem_filter.mp hb).1⟩
    have hcov : ∀ a ∈ r.answers, ∃ b ∈ acc'.answers, a.map.sameAs b.map = true := by
      intro a ha
      by_cases h : acc.answers.any (fun b => a.map.sameAs b.map) = true
      · obtain ⟨b, hb, hab⟩ := List.any_eq_true.mp h
        exact ⟨b, List.mem_append_left _ hb, hab⟩
      · exact ⟨a, List.mem_append_right _ (List.mem_filter.mpr ⟨ha, by simp [h]⟩),
          sameAs_refl _⟩
    by_cases hr : r.flags.exhaustive = true
    · rw [hstep, ite_eq_left hr]
      exact ⟨n, List.mem_cons_self, hr, hcov, hfr'⟩
    · rw [hstep, ite_eq_right hr] at hex ⊢
      cases ns with
      | nil => simp only [searchRounds] at hex; exact absurd hex hr
      | cons n₂ ns₂ =>
        obtain ⟨n', hn', h1, h2, h3⟩ := ih acc' (by simp)
          (fun m hm => hfr'.mono (hp.1 m hm)) hp.2 hex
        exact ⟨n', List.mem_cons_of_mem _ hn', h1, h2, h3⟩

/-- **E2: theorem E for the list `Refining.search` reports.** For a good refining program,
if the search reports exhaustive, there is a round `n` (the last one it ran) such that,
at every fuel `m ≥ n`, every coherent `σ` and `v` with `sem σ (P m s₀) = value v` are
covered by a reported answer `(a, D)`: `σ ⊨ D` and `v = a[σ]`. -/
theorem Refining.search_complete (P : Refining α) (hG : ∀ n, Completes.Good (P.run n Supply.root))
    (k budget : Nat) (hex : (P.search k budget).flags.exhaustive = true) :
    ∃ n ∈ rounds k, ∀ m, n ≤ m → ∀ (σ : Valuation) (v : β), Coherent σ →
      Semantics.sem σ (P.run m Supply.root) = .value v →
      ∃ a ∈ (P.search k budget).answers, (σ ⊨ a.map) ∧ Instance σ a.value v := by
  have hne : rounds k ≠ [] := by
    unfold rounds; split
    · exact List.cons_ne_nil _ _
    · dsimp only; split
      · exact List.ne_nil_of_mem (List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos _), rfl⟩)
      · exact List.ne_nil_of_mem (List.mem_append_right _ (List.mem_singleton_self k))
  obtain ⟨n, hn, hexn, hcov, hfr⟩ := searchRounds_stop P.run budget (rounds k) _ hne
    (fun _ _ b hb => by simp at hb) (rounds_sorted k) hex
  refine ⟨n, hn, fun m hnm σ v hc hv => ?_⟩
  obtain ⟨a, ha, hsa, _⟩ := theoremE P budget hnm (hG m) hexn σ v hc hv
  obtain ⟨b, hb, hab⟩ := hcov a ha
  obtain ⟨n', hn'n, hb'⟩ := hfr b hb
  exact ⟨b, hb, suppressed_covers P hG (Nat.le_trans hn'n hnm) hb' hab hc hsa hv⟩

end Rounds

end KicsLean
