import KicsLean.Schedule
import KicsLean.BranchRounds
theorem CleapLibraryModule.KicsLean.IndexedRounds.runtime : True := trivial

/-!
# KicsLean.IndexedRounds: a theorem about a run (step U1)

doc/TASK-U1.md I1–I9, N1–N6; doc/DESIGN.md D36, D40, L19, L24, Q20.

Step K2 proved that the schedule witnesses a leaf for **one term** (`schedule_witnessed`). The
runner `searchPStages` takes one solver for the whole run and grows program fuel too, so each round
runs a different term. This module closes that gap.

* **Indexed rounds** (I1–I3): an `ISchedule` gives, for each index `j`, the stage (fuel, nodes,
  credit) and the solver. `searchIStages` runs a list of indices; the witness stream tags an entry
  with its round's index beside its fuel. The radius is the solver's configuration, chosen by the
  schedule; it is not in the store, the branch or `Holds` (D40).
* **N1** (`searchIStages_const`): at a constant solver the indexed runner is `searchPStages`,
  round for round, once the index is forgotten.
* **N3, the run theorem** (`run_witnessed`): for a refining program, one joint derivation at fuel
  `n` is carried, unchanged, to every later term (`JDerivation.mono`), and under a branching bound
  common to those terms one stage `J` serves the whole run (`schedule_threshold`, N2, which does not
  mention the term; in `KicsLean.Schedule`).
* **N4** (`run_stream`): with stopping off, every run longer than `J` has the leaf's witness in its
  stream at every round from `J` on, tagged with index and fuel.
* **N5** (`run_stream_stop`): with stopping on, the run has it, or ended at an exhaustive round
  whose candidates cover the derivation's solution.
* **N6** (`branch_witnessed_model`, `searchP_witnessed_model`): the returned model is the one the
  valuation reads on the columns the log lists.

Nothing here claims discovery of every source answer (Q26), refutation, or a bound on work, or
anything where the exact store is not built (I9).
-/

namespace KicsLean

open Linear

/-! ## Indexed rounds (I1–I3) -/

/-- **I1. An indexed schedule**: for each index, the stage and the solver. -/
structure ISchedule where
  stage : Nat → PStage
  solver : Nat → List Atom → Verdict

/-- The constant case: one solver for every index. -/
def ISchedule.const (solver : List Atom → Verdict) (stage : Nat → PStage) : ISchedule :=
  ⟨stage, fun _ => solver⟩

/-- **The reference schedule** (W1): index `j` has fuel, nodes and credit `2 ^ j`, and the reference
solver of radius `j`. The radius is the solver's configuration (I2). -/
def refSchedule (closer : List Atom → Option Comb) : ISchedule :=
  ⟨fun j => ⟨2 ^ j, 2 ^ j, 2 ^ j⟩, fun j => refSolverC closer j⟩

/-- A run over indexed rounds: the snapshot of the last round run, the witness stream tagged with
**index** and fuel (I3), and per round its index, stage, nodes and fuel spent. -/
structure IRounds (α : Type) where
  last : PSearchResult α
  witnesses : List (Nat × Nat × Candidate α)
  perRound : List (Nat × PStage × Nat × Nat)

/-- The start of a run: no round ran. -/
def IRounds.start {α : Type} : IRounds α := ⟨⟨[], Flags.noRun, [], 0, 0, 0⟩, [], []⟩

/-- Forget the index. -/
def IRounds.forget {α : Type} (r : IRounds α) : PRounds α :=
  ⟨r.last, r.witnesses.map (·.2), r.perRound.map (·.2)⟩

/-- The witnessed candidates of a round, tagged with its index and fuel. -/
def witnessedAtI {α : Type} (j n : Nat) (cs : List (Candidate α)) : List (Nat × Nat × Candidate α) :=
  (witnessedAt n cs).map fun p => (j, p)

section Indexed

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] (S : TypingCtx) (slice : Nat)

/-- The round of index `j`. -/
def roundI (sch : ISchedule) (P : Program α) (j : Nat) : PSearchResult α :=
  searchP S (sch.solver j) (sch.stage j).credit slice (P (sch.stage j).fuel Supply.root)
    (sch.stage j).nodes

/-- **Indexed rounds.** As `searchPStages`, with the solver chosen per index. -/
def searchIStages (sch : ISchedule) (stop : Bool) (P : Program α) : List Nat → IRounds α → IRounds α
  | [], acc => acc
  | j :: js, acc =>
    let r := roundI S slice sch P j
    let acc' : IRounds α := ⟨r, acc.witnesses ++ witnessedAtI j (sch.stage j).fuel r.candidates,
      acc.perRound ++ [(j, sch.stage j, r.nodes, r.spent)]⟩
    if stop && r.exhaustive then acc' else searchIStages sch stop P js acc'

omit [NonDet α] [Normalize α] in
theorem witnessedAtI_forget (j n : Nat) (cs : List (Candidate α)) :
    (witnessedAtI j n cs).map (·.2) = witnessedAt n cs := by
  simp [witnessedAtI, List.map_map, Function.comp_def]

/-- **N1.** At a constant solver, the indexed runner is `searchPStages`, round for round. -/
theorem searchIStages_const (solver : List Atom → Verdict) (stage : Nat → PStage) (stop : Bool)
    (P : Program α) : ∀ (js : List Nat) (acc : IRounds α),
      (searchIStages S slice (ISchedule.const solver stage) stop P js acc).forget =
        searchPStages S solver slice stop P (js.map stage) acc.forget
  | [], acc => rfl
  | j :: js, acc => by
    have ih := searchIStages_const solver stage stop P js
    simp only [searchIStages, List.map_cons, searchPStages]
    have hr : roundI S slice (ISchedule.const solver stage) P j = roundP S solver slice P (stage j) :=
      rfl
    rw [hr]
    split
    · simp only [IRounds.forget, List.map_append, witnessedAtI_forget, List.map_cons, List.map_nil,
        ISchedule.const]
    · rw [ih]
      simp only [IRounds.forget, List.map_append, witnessedAtI_forget, List.map_cons, List.map_nil,
        ISchedule.const]

/-- The stream only grows. -/
theorem searchIStages_mono (sch : ISchedule) (stop : Bool) (P : Program α) :
    ∀ (js : List Nat) (acc : IRounds α) {w : Nat × Nat × Candidate α}, w ∈ acc.witnesses →
      w ∈ (searchIStages S slice sch stop P js acc).witnesses
  | [], _, _, h => h
  | j :: js, acc, w, h => by
    simp only [searchIStages]
    have h' : w ∈ acc.witnesses ++ witnessedAtI j (sch.stage j).fuel
        (roundI S slice sch P j).candidates := List.mem_append_left _ h
    split
    · exact h'
    · exact searchIStages_mono sch stop P js _ h'

omit [NonDet α] [Normalize α] in
theorem mem_witnessedAtI {j n : Nat} {c : Candidate α} {w : List Int} (hl : c.label = .witnessed w) :
    ∀ {cs : List (Candidate α)}, c ∈ cs → (j, n, c) ∈ witnessedAtI j n cs
  | c' :: cs, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [witnessedAtI, witnessedAt, hl]
    · have := mem_witnessedAtI (j := j) (n := n) hl h
      simp only [witnessedAtI, witnessedAt, List.filterMap_cons] at this ⊢
      split <;> simp_all

/-- A witnessed candidate of a round that ran is in the stream, tagged with index and fuel: with
stopping off, every listed round runs. -/
theorem searchIStages_of_round (sch : ISchedule) (P : Program α) :
    ∀ (js : List Nat) (acc : IRounds α) {j : Nat} {c : Candidate α} {w : List Int}, j ∈ js →
      c ∈ (roundI S slice sch P j).candidates → c.label = .witnessed w →
      (j, (sch.stage j).fuel, c) ∈ (searchIStages S slice sch false P js acc).witnesses
  | j' :: js, acc, j, c, w, hj, hc, hl => by
    simp only [searchIStages, Bool.false_and, Bool.false_eq_true, ite_false]
    rcases List.mem_cons.mp hj with rfl | hj
    · exact searchIStages_mono S slice sch false P js _
        (List.mem_append_right _ (mem_witnessedAtI hl hc))
    · exact searchIStages_of_round sch P js _ hj hc hl

/-- With stopping on: a witnessed candidate of a listed round is in the stream, or the run ended
at an exhaustive round. -/
theorem searchIStages_of_round_stop (sch : ISchedule) (P : Program α) :
    ∀ (js : List Nat) (acc : IRounds α) {j : Nat} {c : Candidate α} {w : List Int}, j ∈ js →
      c ∈ (roundI S slice sch P j).candidates → c.label = .witnessed w →
      (j, (sch.stage j).fuel, c) ∈ (searchIStages S slice sch true P js acc).witnesses ∨
        (searchIStages S slice sch true P js acc).last.exhaustive = true
  | j' :: js, acc, j, c, w, hj, hc, hl => by
    simp only [searchIStages, Bool.true_and]
    by_cases hx : (roundI S slice sch P j').exhaustive = true
    · rw [ite_eq_left hx]; exact .inr hx
    · rw [ite_eq_right hx]
      rcases List.mem_cons.mp hj with rfl | hj
      · exact .inl (searchIStages_mono S slice sch true P js _
          (List.mem_append_right _ (mem_witnessedAtI hl hc)))
      · exact searchIStages_of_round_stop sch P js _ hj hc hl

/-- The snapshot of a run over some indices is one round's result. -/
theorem searchIStages_last (sch : ISchedule) (stop : Bool) (P : Program α) :
    ∀ (js : List Nat) (acc : IRounds α), js ≠ [] →
      ∃ j ∈ js, (searchIStages S slice sch stop P js acc).last = roundI S slice sch P j
  | [], _, h => absurd rfl h
  | j :: js, acc, _ => by
    simp only [searchIStages]
    split
    · exact ⟨j, List.mem_cons_self .., rfl⟩
    · cases js with
      | nil => exact ⟨j, List.mem_cons_self .., rfl⟩
      | cons j' js' =>
        obtain ⟨j'', hm, he⟩ := searchIStages_last sch stop P (j' :: js') _ (fun h => nomatch h)
        exact ⟨j'', List.mem_cons_of_mem _ hm, he⟩

/-- Every witness of a run from the start comes from one round, at that round's index and fuel. -/
theorem searchIStages_witness (sch : ISchedule) (stop : Bool) (P : Program α) :
    ∀ (js : List Nat) (acc : IRounds α) {j n : Nat} {c : Candidate α},
      (j, n, c) ∈ (searchIStages S slice sch stop P js acc).witnesses →
      (j, n, c) ∈ acc.witnesses ∨ (j ∈ js ∧ (sch.stage j).fuel = n ∧
        c ∈ (roundI S slice sch P j).candidates ∧ ∃ w, c.label = .witnessed w)
  | [], _, _, _, _, h => .inl h
  | j' :: js, acc, j, n, c, h => by
    simp only [searchIStages] at h
    have hstep : (j, n, c) ∈ acc.witnesses ++
          witnessedAtI j' (sch.stage j').fuel (roundI S slice sch P j').candidates →
        (j, n, c) ∈ acc.witnesses ∨ (j ∈ j' :: js ∧ (sch.stage j).fuel = n ∧
          c ∈ (roundI S slice sch P j).candidates ∧ ∃ w, c.label = .witnessed w) := by
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact .inl hm
      · simp only [witnessedAtI, List.mem_map] at hm
        obtain ⟨⟨n', c'⟩, hp, he⟩ := hm
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        obtain ⟨h1, h2, h3⟩ := mem_witnessedAt hp
        exact .inr ⟨List.mem_cons_self .., h1.symm, h2, h3⟩
    split at h
    · exact hstep h
    · rcases searchIStages_witness sch stop P js _ h with h | ⟨hm, h1, h2, h3⟩
      · exact hstep h
      · exact .inr ⟨List.mem_cons_of_mem _ hm, h1, h2, h3⟩

/-- **Presence**, indexed: every witness of a run from the start is an answer of the program at
its round's fuel. -/
theorem searchIStages_present (sch : ISchedule) (stop : Bool) (P : Program α)
    (hG : ∀ n, Simulates.Good [] (P n Supply.root)) (ht : ∀ n, TermTyping.Typed S (P n Supply.root))
    (js : List Nat) {j n : Nat} {c : Candidate α}
    (h : (j, n, c) ∈ (searchIStages S slice sch stop P js IRounds.start).witnesses) :
    ∃ (σ : Valuation) (v : β), c.answer.branch.Holds S σ ∧ Instance σ c.answer.value v ∧
      BranchTerm.semA σ (P n Supply.root) = .value v := by
  rcases searchIStages_witness S slice sch stop P js IRounds.start h with h | ⟨_, hf, hc, w, hw⟩
  · cases h
  · subst hf
    obtain ⟨σ, v, hH, hI⟩ := searchP_witnessed _ (hG _) (ht _) hc hw
    exact ⟨σ, v, hH, hI, searchP_sound _ (hG _) (ht _) hc hH hI⟩

end Indexed

/-! ## A fixed radius returns models inside its box (the control of U1.0) -/

/-- Every model leaf of the driver was proposed by the solver, on some store. -/
theorem solveW_model_proposed (solver : List Atom → Verdict) :
    ∀ (d b : Nat) (Γ : List Atom) {m : List Int} {Δ : List Atom},
      Leaf.model m Δ ∈ (solveW solver d b Γ).1 → ∃ Γ', solver Γ' = .model m
  | 0, _, _, _, _, h => by simp [solveW] at h
  | _ + 1, 0, _, _, _, h => by simp [solveW] at h
  | d + 1, b + 1, Γ, m, Δ, h => by
    simp only [solveW] at h
    split at h
    · split at h
      · exact solveW_model_proposed solver d b _ h
      · simp at h
    · rcases List.mem_append.mp h with h | h
      · exact solveW_model_proposed solver d b _ h
      · exact solveW_model_proposed solver d _ _ h
    · split at h <;> simp at h
    · rename_i m' hs
      split at h
      · simp only [List.mem_singleton, Leaf.model.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨Γ, hs⟩
      · simp at h
    · simp at h

/-- The box enumeration of radius `r` proposes only points of `[-r, r]`. -/
theorem boxStep_model_le {r : Nat} {Γ : List Atom} {m : List Int} (h : boxStep r Γ = .model m) :
    ∀ x ∈ m, x.natAbs ≤ r := by
  unfold boxStep at h
  split at h
  · cases h
  · rename_i hb
    split at h
    · cases h
    · rename_i hf
      cases h
      intro x hx
      obtain ⟨i, hir, rfl⟩ := List.mem_map.mp hx
      have h1 : ¬ (lo r Γ i < hi r Γ i) := fun hlt => by
        have := List.find?_eq_none.mp hf i hir
        simp only [decide_eq_true_eq] at this
        exact this hlt
      have h2 : badCol r Γ i = false := by
        cases hc : badCol r Γ i
        · rfl
        · exact absurd (List.any_eq_true.mpr ⟨i, hir, hc⟩) hb
      simp only [badCol, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h2
      omega

/-- **The fixed-radius control** (U1.0): every model the driver returns with the reference solver of
radius `r` lies in `[-r, r]`, at every budget. A store whose models all lie outside the box is never
witnessed at that radius, however much credit is given. -/
theorem refSolverC_model_le (closer : List Atom → Option Comb) (r f : Nat) (Γ : List Atom)
    {m : List Int} {Δ : List Atom} (h : Leaf.model m Δ ∈ solve (refSolverC closer r) f Γ) :
    ∀ x ∈ m, x.natAbs ≤ r := by
  obtain ⟨Γ', hΓ'⟩ := solveW_model_proposed _ f f Γ h
  rcases refSolverC_cases closer r Γ' with ⟨c, -, hc⟩ | hb
  · rw [hc] at hΓ'; cases hΓ'
  · rw [hb] at hΓ'; exact boxStep_model_le hΓ'

/-- **Where the exact store is not built** (I9, Z3): a leaf with a non-empty log is unresolved, for
every solver and every credit. More credit cannot fix it. -/
theorem leafLabel_unbuilt (S : TypingCtx) (solver : List Atom → Verdict) (credit : Nat) {b : Branch}
    (hne : b.log.isEmpty = false) (hE : exactStore S b.map b.clog.cols = none) :
    leafLabel S solver credit b = some .unresolved := by
  unfold leafLabel
  rw [ite_eq_right (by rw [hne]; exact Bool.false_ne_true), hE]

/-! ## N3–N5: the run -/

section Run

variable {α β : Type} [NonDet α] [Normalize α] [ApproxOrder α] [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β] [LawfulBProbe α] (S : TypingCtx)

omit [ApproxOrder α] [LawfulBProbe α] in
theorem JPath.valid_end {t : α} {σ : Valuation} {b b' : Branch} {d : Nat}
    (h : JPath S t σ b d b') : b'.Valid S := by
  induction h with
  | nil hv _ => exact hv
  | step _ _ _ _ ih => exact ih

/-- The derivation's leaf at any fuel from `n` on. -/
theorem JDerivation.refine (P : Refining α) {n m : Nat} (h : n ≤ m) {σ : Valuation} {d : Nat}
    {b : Branch} {v : α} (hD : JDerivation S (P.run n Supply.root) σ d b v) :
    JDerivation S (P.run m Supply.root) σ d b v :=
  hD.mono (β := β) (P.refines Supply.root h)

/-- **N3, the run theorem.** For a refining program, a joint derivation at fuel `n` with a
non-empty log, an exact leaf store and a model, and a branching bound `A` common to the terms at
fuel `m ≥ n`: there is one stage `J` such that every round `j ≥ J` of the reference schedule
(fuel, credit and nodes `2 ^ j`, reference solver of radius `j`, any closer) has a witnessed
candidate on the derivation's branch, which holds under the derivation's valuation. The same
derivation is carried to every later term (I4). -/
theorem run_witnessed (closer : List Atom → Option Comb) (slice : Nat) (P : Refining α) {n : Nat}
    {σ : Valuation} {A d : Nat} (hA : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) A)
    {b : Branch} {v : α} (hD : JDerivation S (P.run n Supply.root) σ d b v)
    (hne : b.log.isEmpty = false) {E : ExactStore} (hE : exactStore S b.map b.clog.cols = some E)
    {ρ : Nat → Int} (hρ : Linear.Models ρ (E.atoms ++ b.clog.toAtoms)) :
    ∃ J, ∀ j, J ≤ j → ∃ m, ⟨⟨v, b⟩, .witnessed m⟩ ∈
      (roundI S slice (refSchedule closer) P.run j).candidates ∧ b.Holds S σ := by
  obtain ⟨J, hJ⟩ := schedule_threshold A d slice n (E.atoms ++ b.clog.toAtoms) ρ
  refine ⟨J, fun j hj => ?_⟩
  obtain ⟨hn, hb, hr, hc⟩ := hJ j hj
  have hle : n ≤ 2 ^ j := Nat.le_of_lt (Nat.lt_of_le_of_lt hn (lt_two_pow_self' j))
  exact witnessed_of_derivation S closer slice (hA _ hle) (hD.refine S P hle) hne hE hρ hr hb hc

/-- **N4, the stream** (stopping off): every run of the reference schedule over `0, …, k` has the
leaf's witness at every round `j` from `J` to `k`, tagged with index `j` and fuel `2 ^ j`. -/
theorem run_stream (closer : List Atom → Option Comb) (slice : Nat) (P : Refining α) {n : Nat}
    {σ : Valuation} {A d : Nat} (hA : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) A)
    {b : Branch} {v : α} (hD : JDerivation S (P.run n Supply.root) σ d b v)
    (hne : b.log.isEmpty = false) {E : ExactStore} (hE : exactStore S b.map b.clog.cols = some E)
    {ρ : Nat → Int} (hρ : Linear.Models ρ (E.atoms ++ b.clog.toAtoms)) :
    ∃ J, ∀ k j, J ≤ j → j ≤ k → ∃ m, (j, 2 ^ j, ⟨⟨v, b⟩, .witnessed m⟩) ∈
      (searchIStages S slice (refSchedule closer) false P.run (List.range (k + 1))
        IRounds.start).witnesses ∧ b.Holds S σ := by
  obtain ⟨J, hJ⟩ := run_witnessed S closer slice P hA hD hne hE hρ
  refine ⟨J, fun k j hj hk => ?_⟩
  obtain ⟨m, hm, hH⟩ := hJ j hj
  exact ⟨m, searchIStages_of_round S slice (refSchedule closer) P.run _ _
    (List.mem_range.mpr (Nat.lt_succ_of_le hk)) hm rfl, hH⟩

/-- **N5, the stream with stopping on.** For a program good and typed at every fuel, every run of
the reference schedule over `0, …, k` with `k ≥ J` either has the leaf's witness in its stream at
some round from `J` on, or ended at an exhaustive round whose candidates, all witnessed, cover the
derivation's solution: every instance `w` of its value under its valuation. Neither the same
model nor a round that never ran is promised. -/
theorem run_stream_stop (closer : List Atom → Option Comb) (slice : Nat) (P : Refining α)
    (hG : ∀ n, Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root)) {n : Nat}
    {σ : Valuation} {A d : Nat} (hA : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) A)
    {b : Branch} {v : α} (hD : JDerivation S (P.run n Supply.root) σ d b v)
    (hne : b.log.isEmpty = false) {E : ExactStore} (hE : exactStore S b.map b.clog.cols = some E)
    {ρ : Nat → Int} (hρ : Linear.Models ρ (E.atoms ++ b.clog.toAtoms)) :
    ∃ J, ∀ k, J ≤ k →
      let R := searchIStages S slice (refSchedule closer) true P.run (List.range (k + 1))
        IRounds.start
      (∃ j m, J ≤ j ∧ j ≤ k ∧ (j, 2 ^ j, ⟨⟨v, b⟩, .witnessed m⟩) ∈ R.witnesses) ∨
      (R.last.exhaustive = true ∧ ∀ w : β, Instance σ v w →
        ∃ c ∈ R.last.candidates, c.answer.branch.Holds S σ ∧ Instance σ c.answer.value w ∧
          ∃ m, c.label = .witnessed m) := by
  obtain ⟨J, hJ⟩ := run_witnessed S closer slice P hA hD hne hE hρ
  refine ⟨J, fun k hk => ?_⟩
  obtain ⟨m, hm, -⟩ := hJ J (Nat.le_refl _)
  rcases searchIStages_of_round_stop S slice (refSchedule closer) P.run (List.range (k + 1))
      IRounds.start (List.mem_range.mpr (Nat.lt_succ_of_le hk)) hm rfl with h | hx
  · exact .inl ⟨J, m, Nat.le_refl _, hk, h⟩
  · refine .inr ⟨hx, fun w hI => ?_⟩
    obtain ⟨j₀, -, hl⟩ := searchIStages_last S slice (refSchedule closer) true P.run
      (List.range (k + 1)) IRounds.start (List.ne_nil_of_mem (List.mem_range.mpr (Nat.zero_lt_succ k)))
    have hx' := hx
    rw [hl] at hx' ⊢
    -- the solution, at a fuel past both the derivation's and the exhaustive round's
    let M := max n (2 ^ j₀)
    have hD' := hD.refine S P (Nat.le_max_left n (2 ^ j₀))
    have hH := hD'.1.holds_end
    have hV := JPath.valid_end S hD'.1
    have hsol : BranchTerm.semA σ (P.run M Supply.root) = .value w :=
      branch_sound (hG M) hV hD'.2 hH hI
    have hxe := hx'
    simp only [roundI, refSchedule, PSearchResult.exhaustive, Flags.exhaustive, Bool.and_eq_true,
      Bool.not_eq_true', List.isEmpty_iff] at hxe
    obtain ⟨⟨⟨hnc, hbc⟩, _⟩, href⟩ := hxe
    obtain ⟨c, hc, hcH, hcI⟩ := searchP_covers_later S (refSolverC closer j₀) slice P
      (Nat.le_max_right n (2 ^ j₀)) (2 ^ j₀) (2 ^ j₀) (hG M) (ht M) hnc hbc href hH.coherent
      hH.wellTyped hsol
    exact ⟨c, hc, hcH, hcI, searchP_exhaustive hx' c hc⟩

end Run

/-! ## N6: the returned model (I8) -/

section Model

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] {S : TypingCtx}

/-- **The certificate** a client checks before showing numbers as bindings (I8): the valuation
reads, on every listed column, the number the model gives it. -/
def ModelCert (σ : Valuation) (cols : List ID) (m : List Int) : Prop :=
  NatAt σ cols ∧ ∀ k, k < cols.length → envAt σ cols k = envOf m k

/-- **N6 for one branch.** A witnessed leaf with a non-empty log: some valuation holds for the
branch, gives the value an instance, and reads, on every column the log lists, the number the
returned model `m` gives that column (through the decoding of the exact store). Columns the log
does not list (private columns of the store) are not mentioned. Since step S7 the store's columns are
the canonized log's, and `m` is the solver's model expanded to the raw columns (`AtomLog.expand`):
Z2 (`AtomLog.expand_cert`) is the step from one to the other. -/
theorem branch_witnessed_model {solver : List Atom → Verdict} {credit : Nat} {t : α}
    (ht : TermTyping.Typed S t) {b : Branch} {a : α} (hV : b.Valid S)
    (hp : BranchProbe.bprobe b t = .value a) {m : List Int}
    (hlab : leafLabel S solver credit b = some (.witnessed m)) (hne : b.log.isEmpty = false) :
    ∃ (σ : Valuation) (v : β), b.Holds S σ ∧ Instance σ a v ∧ ModelCert σ b.log.cols m := by
  have hpe : Normalize.probe b.map (BranchTerm.erase t) = .value a := by
    rcases BranchTerm.bprobe_cases b t with ⟨g, a', h, _⟩ | ⟨g, a', _, h, _, _⟩ | h
    · rw [hp] at h; cases h
    · rw [hp] at h; cases h
    · rw [hp] at h
      generalize Normalize.probe b.map (BranchTerm.erase t) = q at h ⊢
      cases q <;> simp_all [BProbe.lift]
  have hvt := TermTyping.probe_value hV.compat (BranchTerm.erase_typed (S := S) ht) hpe
  unfold leafLabel at hlab
  rw [ite_eq_right (by rw [hne]; exact Bool.false_ne_true)] at hlab
  split at hlab
  · cases hlab
  · rename_i E hE
    dsimp only at hlab
    split at hlab
    · cases hlab
    · split at hlab
      · rename_i m' hm
        cases hlab
        obtain ⟨Δ, hΔ⟩ := findSome_modelOf _ hm
        have hmod := solve_model_sound solver credit _ _ Δ hΔ
        obtain ⟨hmE, hmA⟩ := models_append.mp hmod
        obtain ⟨hbs, D', hadd, hws'⟩ := exact_pins_add hV.ws hE (envOf m')
        have hC' := addBinds_compatible hV.compat (pins_ok hE (envOf m')) hadd
        obtain ⟨hc', hs', hso⟩ := smodel_spec hws' hC'
        obtain ⟨hsD, hsP⟩ := (DecisionMap.addBinds_sat_iff hV.ws hbs hadd hc').mp hs'
        obtain ⟨hN, henv⟩ := pinned_env hV.ws hE hmE hc' hsD hsP
        have hA : b.log.AllTrue (smodel S D') :=
          (hV.allTrue_clog hc' hsD).mp
            (AtomLog.true_iff.mpr ⟨hN, (models_congr b.clog.atomsWithin henv).mpr hmA⟩)
        obtain ⟨v, hv⟩ := TermTyping.sem_value hso hvt
        -- Z2: the canonical model, expanded, is the valuation's reading of the raw columns
        exact ⟨smodel S D', v, ⟨hc', hso, hsD, hA⟩, hv,
          AtomLog.expand_cert hV.ws (fun e he x hx => (hV.refs e he x hx).1) hc' hsD hN henv⟩
      · cases hlab

/-- **N6 for `searchP`.** A witnessed candidate with a non-empty log, of a round of a good, typed
term: one valuation holds for its branch, gives its value an instance, and agrees with the returned
model on the listed columns. `searchP_witnessed` is its projection. -/
theorem searchP_witnessed_model {solver : List Atom → Verdict} {credit : Nat} {slice : FeePolicy}
    {t : α} (budget : Nat) (hG : Simulates.Good [] t) (ht : TermTyping.Typed S t) {c : Candidate α}
    (hc : c ∈ (searchP S solver credit slice t budget).candidates) {m : List Int}
    (hl : c.label = .witnessed m) (hne : c.answer.branch.log.isEmpty = false) :
    ∃ (σ : Valuation) (v : β), c.answer.branch.Holds S σ ∧ Instance σ c.answer.value v ∧
      ModelCert σ c.answer.branch.log.cols m := by
  obtain ⟨k, hx, hlab⟩ := mem_searchP hc
  obtain ⟨hV, hp⟩ := pbfs_valid hG ht budget _ hx
  rw [hl] at hlab
  exact branch_witnessed_model ht hV hp hlab hne

end Model

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.searchIStages_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchIStages_const
/-- info: 'KicsLean.run_witnessed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms run_witnessed
/-- info: 'KicsLean.run_stream' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms run_stream
/-- info: 'KicsLean.run_stream_stop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms run_stream_stop
/-- info: 'KicsLean.searchIStages_present' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchIStages_present
/-- info: 'KicsLean.searchP_witnessed_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchP_witnessed_model
/-- info: 'KicsLean.refSolverC_model_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms refSolverC_model_le

end KicsLean
