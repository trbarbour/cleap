import KicsLean.FairSound
import KicsLean.Levels
theorem CleapLibraryModule.KicsLean.FairDiscovery.runtime : True := trivial

/-!
# KicsLean.FairDiscovery: the fair schedule finds every derivation (step F1, F1.3)

doc/TASK-F1.md, K1, K2, K5, T6; doc/DESIGN.md L19, Q18.

* `Derivation.mono`: a derivation at fuel `n` is a derivation at every larger fuel, for a
  refining program with a lawful probe (more fuel changes a probe only where it was `cut`,
  and a `cut` node has no children).
* `Refining.searchOver_discovers`: **any** list of stages well-typed in fuel covers every instance
  of a derivation of depth `d` at fuel `n`, once it contains a stage with fuel `≥ n` and
  nodes `≥ width A d`, where `A` bounds the branching above depth `d` at that stage's fuel.
  Either the run reaches that stage, which reports the derivation, or it stopped earlier at
  an exhaustive stage, which covers it by E2.
* `Refining.searchFair_discovers`: the instance at the coupled schedule. From stage
  `fairBound n A d = n + width A d` on (a computable bound, L19's "effective"), every fair run
  covers it.
* `Refining.answers_discovered`: the link to the denotation (K6): a value that the program has
  at fuel `n` under `σ` is covered by every fair run from some stage on, provided the round at
  fuel `n` is finite, i.e. some budget leaves no budget cut.

The branching bound is a hypothesis (K5): `Good` does not bound the arity of a choice, and
without a bound no budget suffices (`Cleap.Tests.Fairness.wide`).
-/

namespace KicsLean

section Discover

variable {α β : Type} [Normalize α] [Semantics α β] [Agrees α β] [Completes α β]
  [ApproxOrder α] [LawfulProbe α]

/-- A node of the tree at fuel `n` is a node of the tree at every larger fuel. -/
theorem levels_mono (P : Refining α) {n m : Nat} (h : n ≤ m) :
    ∀ d, ∀ D ∈ levels (P.run n Supply.root) d, D ∈ levels (P.run m Supply.root) d
  | 0, D, hD => hD
  | d + 1, D, hD => by
    simp only [levels, List.mem_flatMap] at hD ⊢
    obtain ⟨E, hE, hDE⟩ := hD
    refine ⟨E, levels_mono P h d E hE, ?_⟩
    rcases LawfulProbe.probe_approx E (P.refines Supply.root h) with hc | he
    · simp [kids, hc, children] at hDE
    · simp only [kids] at hDE ⊢
      rw [he]; exact hDE

/-- **Persistence.** A derivation at fuel `n` is a derivation at every fuel `m ≥ n`. -/
theorem Derivation.mono (P : Refining α) {n m d : Nat} (h : n ≤ m) {D : DecisionMap} {x : α}
    (hd : Derivation (P.run n Supply.root) d D x) : Derivation (P.run m Supply.root) d D x :=
  ⟨levels_mono P h d D hd.1, Refining.probe_value_mono P h Supply.root D hd.2⟩

omit [Semantics α β] [Agrees α β] [Completes α β] [ApproxOrder α] [LawfulProbe α] in
/-- A stage of the list is reached, so that each of its answers is reported under a `sameAs`
map, unless the run stopped earlier with exhaustive flags. -/
theorem searchStages_reach (P : Program α) {st : Stage} :
    ∀ (sts : List Stage) (acc : SearchResult α), st ∈ sts →
      (∀ a ∈ (searchStage P st).answers, ∃ b ∈ (searchStages true P sts acc).answers,
        a.map.sameAs b.map = true) ∨ (searchStages true P sts acc).flags.exhaustive = true
  | [], _, h => by cases h
  | s :: sts, acc, hst => by
    let r := searchStage P s
    let new := r.answers.filter (fun a => !(acc.answers.any (fun b => a.map.sameAs b.map)))
    let acc' : SearchResult α :=
      ⟨acc.answers ++ new, r.flags, acc.perRound ++ [(s.fuel, r.nodes, new.length)]⟩
    have hstep : searchStages true P (s :: sts) acc =
        if r.flags.exhaustive then acc' else searchStages true P sts acc' := by
      simp only [searchStages, Bool.true_and]; rfl
    have hcov : ∀ a ∈ r.answers, ∃ b ∈ acc'.answers, a.map.sameAs b.map = true := by
      intro a ha
      by_cases h : acc.answers.any (fun b => a.map.sameAs b.map) = true
      · obtain ⟨b, hb, hab⟩ := List.any_eq_true.mp h
        exact ⟨b, List.mem_append_left _ hb, hab⟩
      · exact ⟨a, List.mem_append_right _ (List.mem_filter.mpr ⟨ha, by simp [h]⟩),
          sameAs_refl _⟩
    rw [hstep]
    by_cases hr : r.flags.exhaustive = true
    · rw [ite_eq_left hr]; exact Or.inr hr
    · rw [ite_eq_right hr]
      rcases List.mem_cons.mp hst with rfl | hst
      · left
        intro a ha
        obtain ⟨b, hb, hab⟩ := hcov a ha
        exact ⟨b, searchStages_keeps true P sts acc' b hb, hab⟩
      · exact searchStages_reach P sts acc' hst

/-- From a derivation at fuel `n`, under any `σ` that satisfies its map, the program's value
at any fuel `m ≥ n` is the derivation's value under `σ`. -/
theorem sem_of_derivation (P : Refining α) (hG : ∀ n, Completes.Good (P.run n Supply.root))
    {n m d : Nat} (hnm : n ≤ m) {D : DecisionMap} {x : α}
    (hd : Derivation (P.run n Supply.root) d D x) (hws : D.WellScoped) {σ : Valuation}
    (hc : Coherent σ) (hs : σ ⊨ D) {v : β} (hi : Instance σ x v) :
    Semantics.sem σ (P.run m Supply.root) = .value v := by
  have hpm := (Derivation.mono P hnm hd).2
  have he : eval D (P.run m Supply.root) = .value x := by simp [eval, hpm, Probe.toOutcome]
  rw [Agrees.agree hws hc hs (Completes.good_scoped (hG m)) he]
  exact hi

/-- **Fair discovery over any stages.** For a good refining program and stages well-typed in fuel,
every instance of a derivation of depth `d` at fuel `n` is covered, once the list contains a
stage with fuel at least `n` and nodes at least `width A d`, where `A` bounds the branching
above depth `d` at that stage's fuel. -/
theorem Refining.searchOver_discovers (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) (sts : List Stage)
    (hs : sts.Pairwise (fun s t => s.fuel ≤ t.fuel)) {A n d : Nat} {D : DecisionMap} {x : α}
    (hd : Derivation (P.run n Supply.root) d D x) {st : Stage} (hst : st ∈ sts)
    (hn : n ≤ st.fuel) (hA : BranchingUpTo A (P.run st.fuel Supply.root) d)
    (hw : width A d ≤ st.nodes) {σ : Valuation} (hc : Coherent σ) (hsD : σ ⊨ D) {v : β}
    (hi : Instance σ x v) : Covers (P.searchOver sts) v := by
  -- The stage reports the derivation.
  have ha : (⟨x, D⟩ : Answer α) ∈ (searchStage P.run st).answers :=
    searchAt_levels P.run st.fuel hA hw (Nat.le_refl _) (Derivation.mono P hn hd)
  have hws : D.WellScoped := searchAt_wellScoped P.run st.fuel st.nodes (hG st.fuel) _ ha
  rcases searchStages_reach P.run sts _ hst with hreach | hex
  · obtain ⟨b, hb, hab⟩ := hreach _ ha
    obtain ⟨t, _, hbt⟩ := Refining.searchOver_mem P sts b hb
    have hv := sem_of_derivation P hG (Nat.le_trans hn (Nat.le_max_right t.fuel st.fuel)) hd hws
      hc hsD hi
    obtain ⟨hsb, hib⟩ := suppressed_covers P hG (Nat.le_max_left t.fuel st.fuel) hbt hab hc hsD hv
    exact ⟨b, hb, σ, hc, hsb, hib⟩
  · obtain ⟨s0, _, hcov⟩ := Refining.searchOver_complete P hG sts (List.ne_nil_of_mem hst) hs hex
    have hv := sem_of_derivation P hG (Nat.le_trans hn (Nat.le_max_right s0.fuel st.fuel)) hd hws
      hc hsD hi
    obtain ⟨b, hb, hsb, hib⟩ := hcov _ (Nat.le_max_left _ _) σ v hc hv
    exact ⟨b, hb, σ, hc, hsb, hib⟩

/-! ## The coupled schedule -/

theorem lt_two_pow_self : ∀ j : Nat, j < 2 ^ j
  | 0 => by decide
  | j + 1 => by
    rw [Nat.pow_succ]
    have := lt_two_pow_self j
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega

/-- A computable stage from which the fair schedule has both resources: fuel `≥ n` and nodes
`≥ width A d` (for `base ≥ 1`). -/
def fairBound (n A d : Nat) : Nat := n + width A d

theorem fairStage_mem (base : Nat) {j k : Nat} (h : j ≤ k) :
    (⟨2 ^ j, base * 2 ^ j⟩ : Stage) ∈ fairStages base k :=
  List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le h), rfl⟩

/-- **Fair discovery at the coupled schedule** (T6). A derivation of depth `d` at fuel `n`,
with branching at most `A` above depth `d` at every fuel, is covered by every fair run from
stage `fairBound n A d` on, whatever happens at earlier stages. -/
theorem Refining.searchFair_discovers (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) {base : Nat} (hbase : 1 ≤ base)
    {A n d : Nat} (hA : ∀ m, BranchingUpTo A (P.run m Supply.root) d) {D : DecisionMap} {x : α}
    (hd : Derivation (P.run n Supply.root) d D x) {k : Nat} (hk : fairBound n A d ≤ k)
    {σ : Valuation} (hc : Coherent σ) (hsD : σ ⊨ D) {v : β} (hi : Instance σ x v) :
    Covers (P.searchFair k base) v := by
  let j := fairBound n A d
  have hj := lt_two_pow_self j
  refine Refining.searchOver_discovers P hG (fairStages base k) (fairStages_sorted base k) hd
    (fairStage_mem base hk) ?_ (hA _) ?_ hc hsD hi
  · show n ≤ 2 ^ j
    simp only [j, fairBound] at hj ⊢; omega
  · show width A d ≤ base * 2 ^ j
    have : width A d ≤ 2 ^ j := by simp only [j, fairBound] at hj ⊢; omega
    exact Nat.le_trans this (Nat.le_mul_of_pos_left _ hbase)

/-! ## The link to the denotation (K6) -/

omit [Semantics α β] [Agrees α β] [Completes α β] [ApproxOrder α] [LawfulProbe α] in
/-- Every answer of a round is a derivation. -/
theorem searchAt_derivation (P : Program α) (n budget : Nat) :
    ∀ a ∈ (searchAt P n budget).answers, ∃ d, Derivation (P n Supply.root) d a.map a.value := by
  intro a ha
  have hl : ∃ d, a.map ∈ levels (P n Supply.root) d := by
    have := bfs_answers_inv (P n Supply.root) (fun D => ∃ d, D ∈ levels (P n Supply.root) d)
      (fun D ⟨d, hD⟩ D' hD' => ⟨d + 1, List.mem_flatMap.mpr ⟨D, hD, hD'⟩⟩)
      budget [[]] [] ⟨[], Flags.none, 0⟩ (fun D hD => ⟨0, by simp at hD; simp [levels, hD]⟩)
      (fun _ h => by cases h)
    simp only [searchAt, List.mem_reverse] at ha
    exact this a ha
  obtain ⟨d, hd⟩ := hl
  exact ⟨d, hd, probe_of_eval (searchAt_sound P n budget a ha)⟩

omit [ApproxOrder α] [LawfulProbe α] in
/-- E1 for one round without a budget cut (a narrowing cut is allowed): every value of the
program under a coherent `σ` is covered by an answer of the round. -/
theorem searchAt_complete_of_finite (P : Program α) (n budget : Nat)
    (hG : Completes.Good (P n Supply.root))
    (hfin : (searchAt P n budget).flags.budgetCut = false)
    (σ : Valuation) (v : β) (hc : Coherent σ)
    (hv : Semantics.sem σ (P n Supply.root) = .value v) :
    ∃ a ∈ (searchAt P n budget).answers, (σ ⊨ a.map) ∧ Instance σ a.value v := by
  have hcut : (bfs (P n Supply.root) budget [[]] [] ⟨[], Flags.none, 0⟩).flags.budgetCut =
      false := hfin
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

omit [LawfulProbe α] in
/-- A value of the program at fuel `n` under a coherent `σ` comes from a derivation, when the
round at fuel `n` is finite (some budget leaves no budget cut): the round with that budget
finds an answer whose map `σ` satisfies (`searchAt_complete_of_finite`), and every answer of
a round is a derivation (`searchAt_derivation`). -/
theorem derivation_of_sem (P : Refining α) (hG : ∀ n, Completes.Good (P.run n Supply.root))
    {n budget : Nat} (hfin : (searchAt P.run n budget).flags.budgetCut = false)
    {σ : Valuation} {v : β} (hc : Coherent σ)
    (hv : Semantics.sem σ (P.run n Supply.root) = .value v) :
    ∃ d D x, Derivation (P.run n Supply.root) d D x ∧ (σ ⊨ D) ∧ Instance σ x v := by
  obtain ⟨a, ha, hs, hi⟩ := searchAt_complete_of_finite P.run n budget (hG n) hfin σ v hc hv
  obtain ⟨d, hd⟩ := searchAt_derivation P.run n budget a ha
  exact ⟨d, a.map, a.value, hd, hs, hi⟩

/-- **The denotational corollary** (K6). If the program has the value `v` at fuel `n` under
a coherent `σ`, the round at fuel `n` is finite, and branching is bounded by `A` at every fuel,
then every fair run from some computable stage on covers `v`. -/
theorem Refining.answers_discovered (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) {base : Nat} (hbase : 1 ≤ base) {A : Nat}
    (hA : ∀ m, BoundedBranching A (P.run m Supply.root)) {n budget : Nat}
    (hfin : (searchAt P.run n budget).flags.budgetCut = false) {σ : Valuation} {v : β}
    (hc : Coherent σ) (hv : Semantics.sem σ (P.run n Supply.root) = .value v) :
    ∃ k₀, ∀ k, k₀ ≤ k → Covers (P.searchFair k base) v := by
  obtain ⟨d, D, x, hd, hs, hi⟩ := derivation_of_sem P hG hfin hc hv
  exact ⟨fairBound n A d, fun k hk =>
    Refining.searchFair_discovers P hG hbase (fun m => (hA m).upTo d) hd hk hc hs hi⟩

end Discover

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.Refining.searchOver_discovers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refining.searchOver_discovers

/-- info: 'KicsLean.Refining.searchFair_discovers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refining.searchFair_discovers

/-- info: 'KicsLean.Refining.answers_discovered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refining.answers_discovered

/-- info: 'KicsLean.bfs_levels' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bfs_levels

end KicsLean
