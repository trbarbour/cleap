import KicsLean.Fair
import KicsLean.MonoSem
theorem CleapLibraryModule.KicsLean.FairSound.runtime : True := trivial

/-!
# KicsLean.FairSound: soundness and E2 for any list of stages (step F1, F1.2)

doc/TASK-F1.md, T5; doc/DESIGN.md L4, D23, K7 of the brief.

`Refining.searchOver P stages` is the accumulated search of a refining program over any list
of stages (`KicsLean.Fair`); `Refining.searchFair` is the instance at the coupled schedule.
The per-round theorems carry over as for `Refining.search` (`KicsLean.SearchSound`):

* `searchStages_mem`: every reported answer was reported by one of the stages run;
* `Refining.searchOver_answers` (S2), `searchOver_has_instance` (S3);
* `Refining.searchOver_complete` (E2): for a nonempty list of stages well-typed in fuel, an
  exhaustive result covers every value from the stopping stage's fuel on; each stage may have
  its own node budget. Nonempty matters: over no stages the result is the initial
  accumulator, whose flags (`Flags.none`) say exhaustive with no answers;
* `Refining.searchOver_exact`, `Refining.searchOver_covers_iff` (K4), and absence
  (`Refining.searchOver_not_answers_of_empty`, under `MonoSem`);
* `Refining.searchOver_covers_prefix`: coverage only grows with more stages (K7).
-/

namespace KicsLean

variable {α β : Type} [Normalize α]

/-- The accumulated search of a refining program over the given stages, stopping after the
first exhaustive one. -/
def Refining.searchOver [ApproxOrder α] (P : Refining α) (sts : List Stage) : SearchResult α :=
  searchStages true P.run sts startAcc

theorem Refining.searchFair_eq [ApproxOrder α] (P : Refining α) (k base : Nat) :
    P.searchFair k base = P.searchOver (fairStages base k) := rfl

/-- `Refining.search` is the search over constant-budget stages at the fuels of `rounds k`. -/
theorem Refining.search_eq_searchOver [ApproxOrder α] (P : Refining α) (k budget : Nat) :
    P.search k budget = P.searchOver ((rounds k).map fun n => ⟨n, budget⟩) := by
  have hne : rounds k ≠ [] := by
    unfold rounds; split
    · exact List.cons_ne_nil _ _
    · dsimp only; split
      · exact List.ne_nil_of_mem (List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos _), rfl⟩)
      · exact List.ne_nil_of_mem (List.mem_append_right _ (List.mem_singleton_self k))
  rw [Refining.search, searchRounds_eq_searchStages]
  unfold Refining.searchOver
  cases h : rounds k with
  | nil => exact absurd h hne
  | cons n ns => exact searchStages_cons_acc true P.run _ _ [] _ _ []

/-- **W10.** A run over no stages is not exhaustive. -/
theorem Refining.searchOver_nil [ApproxOrder α] (P : Refining α) :
    (P.searchOver []).flags.exhaustive = false := rfl

/-- So an exhaustive run ran at least one stage. -/
theorem Refining.searchOver_ne_nil [ApproxOrder α] (P : Refining α) {sts : List Stage}
    (h : (P.searchOver sts).flags.exhaustive = true) : sts ≠ [] := by
  rintro rfl; rw [Refining.searchOver_nil] at h; cases h

/-- Every answer that the stages report was already accumulated, or was reported by one of
the stages run. -/
theorem searchStages_mem (stop : Bool) (P : Program α) :
    ∀ (sts : List Stage) (acc : SearchResult α), ∀ a ∈ (searchStages stop P sts acc).answers,
      a ∈ acc.answers ∨ ∃ st ∈ sts, a ∈ (searchStage P st).answers
  | [], _, _, ha => Or.inl ha
  | st :: sts, acc, a, ha => by
    simp only [searchStages] at ha
    have hacc : ∀ b ∈ (acc.answers ++ (searchStage P st).answers.filter
        (fun a => !(acc.answers.any (fun b => a.map.sameAs b.map)))),
        b ∈ acc.answers ∨ ∃ t ∈ st :: sts, b ∈ (searchStage P t).answers := by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact Or.inl hb
      · exact Or.inr ⟨st, List.mem_cons_self, (List.mem_filter.mp hb).1⟩
    split at ha
    · exact hacc a ha
    · rcases searchStages_mem stop P sts _ a ha with h | ⟨t, ht, h⟩
      · exact hacc a h
      · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, h⟩

theorem Refining.searchOver_mem [ApproxOrder α] (P : Refining α) (sts : List Stage) :
    ∀ a ∈ (P.searchOver sts).answers, ∃ st ∈ sts, a ∈ (searchStage P.run st).answers := by
  intro a ha
  rcases searchStages_mem true P.run sts _ a ha with h | h
  · cases h
  · exact h

/-- Every reported answer of the accumulator is kept by later stages. -/
theorem searchStages_keeps (stop : Bool) (P : Program α) :
    ∀ (sts : List Stage) (acc : SearchResult α), ∀ a ∈ acc.answers,
      a ∈ (searchStages stop P sts acc).answers
  | [], _, _, ha => ha
  | st :: sts, acc, a, ha => by
    simp only [searchStages]
    split
    · exact List.mem_append_left _ ha
    · exact searchStages_keeps stop P sts _ a (List.mem_append_left _ ha)

/-- **K7, prefix monotonicity.** Every answer reported over `sts` is reported over
`sts ++ more`. -/
theorem searchStages_prefix (P : Program α) :
    ∀ (sts more : List Stage) (acc : SearchResult α), ∀ a ∈ (searchStages true P sts acc).answers,
      a ∈ (searchStages true P (sts ++ more) acc).answers
  | [], more, acc, a, ha => searchStages_keeps true P more acc a ha
  | st :: sts, more, acc, a, ha => by
    simp only [List.cons_append, searchStages] at ha ⊢
    split
    · rename_i hr; rw [ite_eq_left hr] at ha; exact ha
    · rename_i hr; rw [ite_eq_right hr] at ha; exact searchStages_prefix P sts more _ a ha

theorem Refining.searchOver_covers_prefix [ApproxOrder α] [Semantics α β] (P : Refining α)
    (sts more : List Stage) {v : β} (h : Covers (P.searchOver sts) v) :
    Covers (P.searchOver (sts ++ more)) v := by
  obtain ⟨a, ha, rest⟩ := h
  exact ⟨a, searchStages_prefix P.run sts more _ a ha, rest⟩

/-! ## Replay cost (T8): the nodes of every stage run, summed -/

/-- The nodes a run visited, over all its stages. -/
def SearchResult.totalNodes (r : SearchResult α) : Nat := (r.perRound.map fun p => p.2.1).sum

/-- A round visits at most its budget of nodes. -/
theorem bfs_nodes_le (t : α) :
    ∀ (b : Nat) (front back : List DecisionMap) (r : Result α), (bfs t b front back r).nodes ≤ r.nodes + b := by
  intro b
  induction b with
  | zero => intro front back r; cases front <;> cases back <;> simp [bfs]
  | succ b ih =>
    intro front back r
    have hrec : ∀ D p, (record D r p).nodes = r.nodes + 1 := by
      intro D p; cases p <;> rfl
    cases front with
    | cons D front =>
      simp only [bfs, visit]
      have := ih front ((children D (Normalize.probe D t)).reverse ++ back)
        (record D r (Normalize.probe D t))
      rw [hrec] at this; omega
    | nil =>
      simp only [bfs]
      split
      · omega
      · rename_i D front _
        have := ih front (children D (Normalize.probe D t)).reverse (record D r (Normalize.probe D t))
        simp only [visit]
        rw [hrec] at this; omega

theorem searchStage_nodes_le (P : Program α) (st : Stage) : (searchStage P st).nodes ≤ st.nodes := by
  have := bfs_nodes_le (P st.fuel Supply.root) st.nodes [[]] [] ⟨[], Flags.none, 0⟩
  simpa [searchStage, searchAt] using this

theorem searchStages_totalNodes_le (stop : Bool) (P : Program α) :
    ∀ (sts : List Stage) (acc : SearchResult α),
      (searchStages stop P sts acc).totalNodes ≤ acc.totalNodes + (sts.map Stage.nodes).sum
  | [], acc => by simp [searchStages]
  | st :: sts, acc => by
    have h1 := searchStage_nodes_le P st
    simp only [searchStages]
    split
    · simp [SearchResult.totalNodes, List.map_append] at h1 ⊢; omega
    · refine Nat.le_trans (searchStages_totalNodes_le stop P sts _) ?_
      simp only [SearchResult.totalNodes, List.map_append, List.sum_append_nat, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]
      omega

theorem fairStages_nodes_sum (base : Nat) :
    ∀ k, ((fairStages base k).map Stage.nodes).sum + base = base * 2 ^ (k + 1)
  | 0 => by simp [fairStages]; omega
  | k + 1 => by
    have ih := fairStages_nodes_sum base k
    have : fairStages base (k + 1) = fairStages base k ++ [⟨2 ^ (k + 1), base * 2 ^ (k + 1)⟩] := by
      simp [fairStages, List.range_succ]
    rw [this, List.map_append, List.sum_append_nat]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [show base * 2 ^ (k + 1 + 1) = base * 2 ^ (k + 1) + base * 2 ^ (k + 1) by
      rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]]
    omega

/-- **The replay bound** (T8). A fair run up to stage `k` visits fewer than
`base * 2 ^ (k + 1)` nodes over all its stages: the restarts cost at most as much again as the
last stage. -/
theorem Refining.searchFair_totalNodes_le [ApproxOrder α] (P : Refining α) (k base : Nat) :
    (P.searchFair k base).totalNodes + base ≤ base * 2 ^ (k + 1) := by
  have h := searchStages_totalNodes_le true P.run (fairStages base k) startAcc
  have := fairStages_nodes_sum base k
  simp only [SearchResult.totalNodes, List.map_nil, List.sum_nil, Nat.zero_add, startAcc] at h
  simp only [Refining.searchFair, SearchResult.totalNodes, startAcc]
  omega

section Sound

variable [Semantics α β] [Agrees α β] [Completes α β] [ApproxOrder α]

/-- **S2 over stages.** Every instance of a reported answer is an answer of the program. -/
theorem Refining.searchOver_answers (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) (sts : List Stage) :
    ∀ a ∈ (P.searchOver sts).answers, ∀ (σ : Valuation) (v : β), Coherent σ →
      (σ ⊨ a.map) → Instance σ a.value v → answersRaw P.run v := by
  intro a ha
  obtain ⟨st, _, hn⟩ := Refining.searchOver_mem P sts a ha
  exact searchAt_answers_good P.run st.fuel st.nodes (hG st.fuel) a hn

/-- **S3 over stages.** Every reported answer has an instance, which is an answer. -/
theorem Refining.searchOver_has_instance (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) (sts : List Stage) :
    ∀ a ∈ (P.searchOver sts).answers, ∃ (σ : Valuation) (v : β), Coherent σ ∧
      (σ ⊨ a.map) ∧ Instance σ a.value v ∧ answersRaw P.run v := by
  intro a ha
  obtain ⟨st, _, hn⟩ := Refining.searchOver_mem P sts a ha
  exact searchAt_has_instance P.run st.fuel st.nodes (hG st.fuel) a hn

/-- Soundness of coverage, for any run, exhaustive or not. -/
theorem Refining.searchOver_answers_of_covers (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) (sts : List Stage) {v : β}
    (h : Covers (P.searchOver sts) v) : answersRaw P.run v := by
  obtain ⟨a, ha, σ, hσ, hs, hi⟩ := h
  exact Refining.searchOver_answers P hG sts a ha σ v hσ hs hi

end Sound

section Complete

variable [Semantics α β] [Agrees α β] [Completes α β] [ApproxOrder α] [LawfulProbe α]

/-- Every reported answer comes from a stage at fuel at most `n`. -/
def FromStages (P : Program α) (n : Nat) (acc : SearchResult α) : Prop :=
  ∀ b ∈ acc.answers, ∃ st : Stage, st.fuel ≤ n ∧ b ∈ (searchStage P st).answers

omit [Semantics α β] [Agrees α β] [Completes α β] [ApproxOrder α] [LawfulProbe α] in
theorem FromStages.mono {P : Program α} {n m : Nat} {acc : SearchResult α}
    (h : FromStages P n acc) (hnm : n ≤ m) : FromStages P m acc :=
  fun b hb => let ⟨st, h1, h2⟩ := h b hb; ⟨st, Nat.le_trans h1 hnm, h2⟩

omit [Semantics α β] [Agrees α β] [Completes α β] [ApproxOrder α] [LawfulProbe α] in
/-- What the early-stopping search leaves when its flags say exhaustive (as
`searchRounds_stop`, with a budget per stage). -/
theorem searchStages_stop (P : Program α) :
    ∀ (sts : List Stage) (acc : SearchResult α), sts ≠ [] →
      (∀ st ∈ sts, FromStages P st.fuel acc) →
      sts.Pairwise (fun s t => s.fuel ≤ t.fuel) →
      (searchStages true P sts acc).flags.exhaustive = true →
      ∃ st ∈ sts, (searchStage P st).flags.exhaustive = true ∧
        (∀ a ∈ (searchStage P st).answers, ∃ b ∈ (searchStages true P sts acc).answers,
          a.map.sameAs b.map = true) ∧
        FromStages P st.fuel (searchStages true P sts acc) := by
  intro sts
  induction sts with
  | nil => intro _ h; exact absurd rfl h
  | cons st sts ih =>
    intro acc _ hfr hp hex
    rw [List.pairwise_cons] at hp
    let r := searchStage P st
    let new := r.answers.filter (fun a => !(acc.answers.any (fun b => a.map.sameAs b.map)))
    let acc' : SearchResult α :=
      ⟨acc.answers ++ new, r.flags, acc.perRound ++ [(st.fuel, r.nodes, new.length)]⟩
    have hstep : searchStages true P (st :: sts) acc =
        if r.flags.exhaustive then acc' else searchStages true P sts acc' := by
      simp only [searchStages, Bool.true_and]; rfl
    have hfr' : FromStages P st.fuel acc' := by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hfr st List.mem_cons_self b hb
      · exact ⟨st, Nat.le_refl _, (List.mem_filter.mp hb).1⟩
    have hcov : ∀ a ∈ r.answers, ∃ b ∈ acc'.answers, a.map.sameAs b.map = true := by
      intro a ha
      by_cases h : acc.answers.any (fun b => a.map.sameAs b.map) = true
      · obtain ⟨b, hb, hab⟩ := List.any_eq_true.mp h
        exact ⟨b, List.mem_append_left _ hb, hab⟩
      · exact ⟨a, List.mem_append_right _ (List.mem_filter.mpr ⟨ha, by simp [h]⟩),
          sameAs_refl _⟩
    by_cases hr : r.flags.exhaustive = true
    · rw [hstep, ite_eq_left hr]
      exact ⟨st, List.mem_cons_self, hr, hcov, hfr'⟩
    · rw [hstep, ite_eq_right hr] at hex ⊢
      cases sts with
      | nil => simp only [searchStages] at hex; exact absurd hex hr
      | cons st₂ sts₂ =>
        obtain ⟨t, ht, h1, h2, h3⟩ := ih acc' (by simp)
          (fun u hu => hfr'.mono (hp.1 u hu)) hp.2 hex
        exact ⟨t, List.mem_cons_of_mem _ ht, h1, h2, h3⟩

/-- **E2 over stages.** For a good refining program and stages well-typed in fuel, if the run
reports exhaustive, there is a stage (the last one run) such that, at every fuel `m` from its
fuel on, every coherent `σ` and `v` with `sem σ (P m s₀) = value v` are covered by a reported
answer. Each stage may have its own node budget. -/
theorem Refining.searchOver_complete (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) (sts : List Stage) (hne : sts ≠ [])
    (hs : sts.Pairwise (fun s t => s.fuel ≤ t.fuel))
    (hex : (P.searchOver sts).flags.exhaustive = true) :
    ∃ st ∈ sts, ∀ m, st.fuel ≤ m → ∀ (σ : Valuation) (v : β), Coherent σ →
      Semantics.sem σ (P.run m Supply.root) = .value v →
      ∃ a ∈ (P.searchOver sts).answers, (σ ⊨ a.map) ∧ Instance σ a.value v := by
  obtain ⟨st, hst, hexn, hcov, hfr⟩ := searchStages_stop P.run sts _ hne
    (fun _ _ b hb => by simp [startAcc] at hb) hs hex
  refine ⟨st, hst, fun m hnm σ v hc hv => ?_⟩
  obtain ⟨a, ha, hsa, _⟩ := theoremE P st.nodes hnm (hG m) hexn σ v hc hv
  obtain ⟨b, hb, hab⟩ := hcov a ha
  obtain ⟨t, htn, hb'⟩ := hfr b hb
  exact ⟨b, hb, suppressed_covers P hG (Nat.le_trans htn hnm) hb' hab hc hsa hv⟩

/-- **Exactness over stages** (as `Refining.search_exact`). -/
theorem Refining.searchOver_exact (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) (sts : List Stage) (hne : sts ≠ [])
    (hs : sts.Pairwise (fun s t => s.fuel ≤ t.fuel))
    (hex : (P.searchOver sts).flags.exhaustive = true) :
    ∃ n₀, ∀ (v : β),
      (Covers (P.searchOver sts) v → answersRaw P.run v) ∧
      ((∃ m σ, n₀ ≤ m ∧ Coherent σ ∧ Semantics.sem σ (P.run m Supply.root) = .value v) →
        Covers (P.searchOver sts) v) := by
  obtain ⟨st, _, hcov⟩ := Refining.searchOver_complete P hG sts hne hs hex
  refine ⟨st.fuel, fun v => ⟨Refining.searchOver_answers_of_covers P hG sts, ?_⟩⟩
  rintro ⟨m, σ, hm, hc, hv⟩
  obtain ⟨a, ha, hsa, hi⟩ := hcov m hm σ v hc hv
  exact ⟨a, ha, σ, hc, hsa, hi⟩

/-- **K4 over stages** (as `Refining.covers_iff`). -/
theorem Refining.searchOver_covers_iff (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) (sts : List Stage) (hne : sts ≠ [])
    (hs : sts.Pairwise (fun s t => s.fuel ≤ t.fuel))
    (hex : (P.searchOver sts).flags.exhaustive = true) (R : β → Prop)
    (hsound : ∀ v, answersRaw P.run v → R v)
    (hsucc : ∀ v, R v → ∃ (σ : Valuation) (m₀ : Nat), Coherent σ ∧
      ∀ m, m₀ ≤ m → Semantics.sem σ (P.run m Supply.root) = .value v) (v : β) :
    Covers (P.searchOver sts) v ↔ R v := by
  obtain ⟨n₀, hexact⟩ := Refining.searchOver_exact P hG sts hne hs hex
  constructor
  · intro h
    exact hsound v ((hexact v).1 h)
  · intro hv
    obtain ⟨σ, m₀, hσ, hm⟩ := hsucc v hv
    exact (hexact v).2 ⟨max n₀ m₀, σ, Nat.le_max_left _ _, hσ, hm _ (Nat.le_max_right _ _)⟩

/-- **Absence over stages**, under `MonoSem`: an exhaustive run with no answers proves that
the program has no answer at any fuel. -/
theorem Refining.searchOver_not_answers_of_empty [MonoSem α β] (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) (sts : List Stage) (hne : sts ≠ [])
    (hs : sts.Pairwise (fun s t => s.fuel ≤ t.fuel))
    (hex : (P.searchOver sts).flags.exhaustive = true)
    (hnil : (P.searchOver sts).answers = []) (v : β) : ¬ answersRaw P.run v := by
  rintro ⟨m, σ, hσ, hv⟩
  obtain ⟨st, _, hcov⟩ := Refining.searchOver_complete P hG sts hne hs hex
  have hv' : Semantics.sem σ (P.run (max st.fuel m) Supply.root) = .value v :=
    MonoSem.sem_mono σ (P.refines Supply.root (Nat.le_max_right _ _)) hv
  obtain ⟨a, ha, _⟩ := hcov _ (Nat.le_max_left _ _) σ v hσ hv'
  rw [hnil] at ha
  cases ha

theorem fairStages_ne_nil (base k : Nat) : fairStages base k ≠ [] := by
  simp [fairStages, List.range_succ]

/-- `List.range` is well-typed (by induction, avoiding library lemmas that use classical logic). -/
theorem range_pairwise_le : ∀ n, (List.range n).Pairwise (· ≤ ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    rw [List.range_succ, List.pairwise_append]
    exact ⟨range_pairwise_le n, List.pairwise_singleton _ _,
      fun a ha b hb => by
        rw [List.mem_singleton] at hb
        rw [hb]; exact Nat.le_of_lt (List.mem_range.mp ha)⟩

/-- The fair stages are well-typed by fuel (and by nodes). -/
theorem fairStages_sorted (base k : Nat) :
    (fairStages base k).Pairwise (fun s t => s.fuel ≤ t.fuel) := by
  unfold fairStages
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun h => Nat.pow_le_pow_right (by decide) h) (range_pairwise_le (k + 1))

end Complete

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.Refining.searchOver_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refining.searchOver_complete

/-- info: 'KicsLean.Refining.searchOver_covers_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refining.searchOver_covers_iff

/-- info: 'KicsLean.Refining.searchOver_not_answers_of_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refining.searchOver_not_answers_of_empty

/-- info: 'KicsLean.Refining.searchFair_totalNodes_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refining.searchFair_totalNodes_le

/-- info: 'KicsLean.searchStages_prefix' does not depend on any axioms -/
#guard_msgs in #print axioms searchStages_prefix

/-- info: 'KicsLean.fairStages_sorted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fairStages_sorted

end KicsLean
