import KicsLean.BranchPrune
import KicsLean.Fair
theorem CleapLibraryModule.KicsLean.BranchRounds.runtime : True := trivial

/-!
# Rounds of the pruned search (step C3c, part 1)

Fable's design review before C3c (recorded in doc/reports/REPORT-C3c.md) fixes the meaning of a
run over rounds, as D23 already says: a constrained run returns a **self-contained snapshot**,
the result of its last round, with candidates, flags and refused keys from one `searchP` call.
Nothing is suppressed or deduplicated across rounds, and no candidates are compared. Beside the
snapshot, an append-only **witness stream** keeps every witnessed candidate of every round, tagged
with its round's fuel; a presence claim is about the program at that fuel.

* `LawfulBProbe`: the branch probe is monotone in the approximation order, as the binding-only
  probe is (`LawfulProbe`), for `N.L` and `Bool.L`.
* `searchP_stable`: a pruned round without a narrowing cut is repeated exactly at every later fuel.
* `searchP_covers_later`: such a round covers every later fuel's solutions.
* `searchPStages` and its laws: the last snapshot is one round's result (`_last`), the first
  exhaustive one under `stop` (`_first`); no stages is not exhaustive (`_nil`); every witness comes
  from a round (`_witness`) and is present (`_present`); the fuel spent is at most the stages'
  credit (`_spent_le`); an exhaustive run covers every later fuel (`_complete`).
-/

namespace KicsLean

open Linear

/-! ## The branch probe is monotone -/

/-- **Monotone branch probes**: refining a term changes its branch probe only where the probe of
the coarser term cuts. -/
class LawfulBProbe (α : Type) [NonDet α] [Normalize α] [ApproxOrder α] {β : Type} [Semantics α β]
    [Simulates α β] [TermTyping α β] [BranchTerm α β] : Prop where
  bprobe_approx : ∀ (b : Branch) {t t' : α}, ApproxOrder.le t t' →
    BranchProbe.bprobe b t = .cut ∨ BranchProbe.bprobe b t' = BranchProbe.bprobe b t

theorem N.L.bprobe_approx (b : Branch) {t t' : N.L} (h : N.L.Approx t t') :
    N.L.bprobe b t = .cut ∨ N.L.bprobe b t' = N.L.bprobe b t := by
  induction h with
  | cut => exact .inl rfl
  | zero => exact .inr rfl
  | succ _ ih =>
    rcases ih with ih | ih
    · exact .inl (by simp only [N.L.bprobe, ih]; rfl)
    · exact .inr (by simp only [N.L.bprobe, ih])
  | @choice i ars alts alts' _ ih =>
    simp only [N.L.bprobe]
    cases hl : b.map.lookup (b.map.canon i) with
    | none => exact .inr rfl
    | some d =>
      cases hk : d.pick ars with
      | none => exact .inr (by simp only [hk])
      | some k => simpa only [hk] using ih k
  | fail => exact .inr rfl
  | hole => exact .inr rfl
  | @guard g c x x' _ ih =>
    cases c with
    | bind bs =>
      simp only [N.L.bprobe]
      cases checkConstraint b.map (.bind bs) with
      | ok => exact ih
      | _ => exact .inr rfl
    | atom a =>
      simp only [N.L.bprobe]
      cases hl : b.log.lookup g with
      | none => exact .inr rfl
      | some a' =>
        by_cases he : a' = a
        · simp only [ite_eq_left he]; exact ih
        · simp only [ite_eq_right he]; exact .inr trivial

theorem Bool.L.bprobe_approx (b : Branch) {t t' : Bool.L} (h : Bool.L.Approx t t') :
    Bool.L.bprobe b t = .cut ∨ Bool.L.bprobe b t' = Bool.L.bprobe b t := by
  induction h with
  | cut => exact .inl rfl
  | false => exact .inr rfl
  | true => exact .inr rfl
  | @choice i ars alts alts' _ ih =>
    simp only [Bool.L.bprobe]
    cases hl : b.map.lookup (b.map.canon i) with
    | none => exact .inr rfl
    | some d =>
      cases hk : d.pick ars with
      | none => exact .inr (by simp only [hk])
      | some k => simpa only [hk] using ih k
  | fail => exact .inr rfl
  | hole => exact .inr rfl
  | @guard g c x x' _ ih =>
    cases c with
    | bind bs =>
      simp only [Bool.L.bprobe]
      cases checkConstraint b.map (.bind bs) with
      | ok => exact ih
      | _ => exact .inr rfl
    | atom a =>
      simp only [Bool.L.bprobe]
      cases hl : b.log.lookup g with
      | none => exact .inr rfl
      | some a' =>
        by_cases he : a' = a
        · simp only [ite_eq_left he]; exact ih
        · simp only [ite_eq_right he]; exact .inr trivial

instance : LawfulBProbe N.L := ⟨fun b _ _ h => N.L.bprobe_approx b h⟩
instance : LawfulBProbe Bool.L := ⟨fun b _ _ h => Bool.L.bprobe_approx b h⟩

/-! ## Stability of the engine -/

section Stable

variable {ν ρ : Type} (visit visit' : ν → ρ → List ν × ρ) (cutF : ρ → ρ)

/-- **Stability.** If every visit agrees with another visit or marks the result with a sticky
`C`, a run that ends without `C` is the same under both. -/
theorem gbfs_stable (C : ρ → Prop) (hv : ∀ n r, visit' n r = visit n r ∨ C (visit n r).2)
    (hCv : ∀ n r, C r → C (visit n r).2) (hCc : ∀ r, C r → C (cutF r)) :
    ∀ (k : Nat) (F B : List ν) (r : ρ), ¬ C (gbfs visit cutF k F B r) →
      gbfs visit' cutF k F B r = gbfs visit cutF k F B r := by
  have hC := gbfs_inv visit cutF (fun _ => True) C (fun n r _ h => ⟨hCv n r h, fun _ _ => trivial⟩)
    hCc
  intro k
  induction k with
  | zero =>
    intro F B r _
    cases F with
    | nil => cases B <;> rfl
    | cons _ _ => rfl
  | succ k ih =>
    intro F B r hn
    cases F with
    | cons n F =>
      simp only [gbfs] at hn ⊢
      rcases hv n r with h | h
      · rw [h]; exact ih _ _ _ hn
      · exact absurd (hC k _ _ _ (fun _ _ => trivial) h) hn
    | nil =>
      simp only [gbfs] at hn ⊢
      cases hbr : B.reverse with
      | nil => rfl
      | cons n F =>
        rw [hbr] at hn
        dsimp only at hn ⊢
        rcases hv n r with h | h
        · rw [h]; exact ih _ _ _ hn
        · exact absurd (hC k _ _ _ (fun _ _ => trivial) h) hn

end Stable

section PStable

variable {α β : Type} [NonDet α] [Normalize α] [ApproxOrder α] [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β] (S : TypingCtx) (solver : List Atom → Verdict)
  (slice : Nat)

omit [ApproxOrder α] in
theorem pvisit_narrowingCut (t : α) (n : Branch × Nat) (r : PResult α)
    (h : r.flags.narrowingCut = true) : (pvisit S solver slice t n r).2.flags.narrowingCut = true := by
  rw [pvisit_eq]
  show (precord S n r _).flags.narrowingCut = true
  cases BranchProbe.bprobe n.1 t <;> simp [precord, h]

omit [ApproxOrder α] in
theorem pvisit_cut (t : α) (n : Branch × Nat) (r : PResult α)
    (h : BranchProbe.bprobe n.1 t = .cut) : (pvisit S solver slice t n r).2.flags.narrowingCut = true := by
  rw [pvisit_eq]
  show (precord S n r _).flags.narrowingCut = true
  rw [h]; rfl

/-- Whether a branch probe is `cut`, decided by cases (no classical logic). -/
instance BProbe.decidableEqCut (p : BProbe α) : Decidable (p = .cut) :=
  match p with
  | .cut => isTrue rfl
  | .value _ => isFalse fun h => nomatch h
  | .fail => isFalse fun h => nomatch h
  | .need _ _ => isFalse fun h => nomatch h
  | .assume _ _ => isFalse fun h => nomatch h
  | .post _ _ => isFalse fun h => nomatch h
  | .clash _ _ => isFalse fun h => nomatch h

variable [LawfulBProbe α]

/-- **Stability of a pruned round.** For a program that refines with fuel, a pruned round without
a narrowing cut is repeated exactly at every later fuel, at the same credit, slice and budget. -/
theorem searchP_stable (P : Refining α) {n m : Nat} (h : n ≤ m) (credit budget : Nat)
    (hc : (searchP S solver credit slice (P.run n Supply.root) budget).flags.narrowingCut = false) :
    searchP S solver credit slice (P.run m Supply.root) budget =
      searchP S solver credit slice (P.run n Supply.root) budget := by
  have hle := P.refines Supply.root h
  have hpb : pbfs S solver slice (P.run m Supply.root) credit budget =
      pbfs S solver slice (P.run n Supply.root) credit budget := by
    refine gbfs_stable (pvisit S solver slice (P.run n Supply.root))
      (pvisit S solver slice (P.run m Supply.root)) pcut
      (fun r => r.flags.narrowingCut = true) ?_ (fun n r h => pvisit_narrowingCut S solver slice _ n r h)
      (fun r h => h) budget _ _ _ ?_
    · intro nd r
      rcases LawfulBProbe.bprobe_approx (β := β) nd.1 hle with hcut | heq
      · exact .inr (pvisit_cut S solver slice _ nd r hcut)
      · left
        simp only [pvisit_eq, heq]
    · intro hn
      have : (searchP S solver credit slice (P.run n Supply.root) budget).flags.narrowingCut =
          true := hn
      rw [hc] at this; cases this
  unfold searchP
  rw [hpb]

/-- **Coverage of later fuel.** A pruned round at fuel `n` with no cut and nothing refused covers
every solution of the program at any fuel `m ≥ n`. -/
theorem searchP_covers_later (P : Refining α) {n m : Nat} (h : n ≤ m) (credit budget : Nat)
    (hG : Simulates.Good [] (P.run m Supply.root)) (ht : TermTyping.Typed S (P.run m Supply.root))
    (hnc : (searchP S solver credit slice (P.run n Supply.root) budget).flags.narrowingCut = false)
    (hcut : (searchP S solver credit slice (P.run n Supply.root) budget).flags.budgetCut = false)
    (href : (searchP S solver credit slice (P.run n Supply.root) budget).refused = [])
    {σ : Valuation} {v : β} (hσ : Coherent σ) (hs : WellTypedValuation S σ)
    (hv : BranchTerm.semA σ (P.run m Supply.root) = .value v) :
    ∃ c ∈ (searchP S solver credit slice (P.run n Supply.root) budget).candidates,
      c.answer.branch.Holds S σ ∧ Instance σ c.answer.value v := by
  have hst := searchP_stable S solver slice P h credit budget hnc
  rw [← hst] at hcut href ⊢
  exact searchP_covers budget hG ht hcut href hσ hs hv

end PStable

/-! ## Rounds -/

/-- The resources of one pruned round: fuel for the program, nodes for the search, and the solver
credit. -/
structure PStage where
  fuel : Nat
  nodes : Nat
  credit : Nat
  deriving DecidableEq, Repr

/-- The coupled schedule with credit: stage `j ≤ k` has fuel `2 ^ j`, nodes `base * 2 ^ j` and
credit `cbase * 2 ^ j`. -/
def fairPStages (base cbase k : Nat) : List PStage :=
  (List.range (k + 1)).map fun j => ⟨2 ^ j, base * 2 ^ j, cbase * 2 ^ j⟩

/-- A run over rounds: the **snapshot** of the last round run, the **witness stream** (every
witnessed candidate of every round, tagged with its fuel; duplicates kept), and per round its
stage, nodes and fuel spent. -/
structure PRounds (α : Type) where
  last : PSearchResult α
  witnesses : List (Nat × Candidate α)
  perRound : List (PStage × Nat × Nat)

/-- The start of a run: no round ran, so the snapshot is not exhaustive (`Flags.noRun`). -/
def PRounds.start {α : Type} : PRounds α := ⟨⟨[], Flags.noRun, [], 0, 0, 0⟩, [], []⟩

/-- The witnessed candidates of a round, tagged with its fuel. -/
def witnessedAt {α : Type} (n : Nat) (cs : List (Candidate α)) : List (Nat × Candidate α) :=
  cs.filterMap fun c => match c.label with
    | .witnessed _ => some (n, c)
    | .unresolved => none

section Rounds

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] (S : TypingCtx) (solver : List Atom → Verdict) (slice : Nat)

/-- One round at a stage. -/
def roundP (P : Program α) (st : PStage) : PSearchResult α :=
  searchP S solver st.credit slice (P st.fuel Supply.root) st.nodes

/-- **Rounds of the pruned search.** Each round is self-contained; the snapshot is replaced, the
witness stream grows. With `stop`, stop after the first exhaustive round. -/
def searchPStages (stop : Bool) (P : Program α) : List PStage → PRounds α → PRounds α
  | [], acc => acc
  | st :: sts, acc =>
    let r := roundP S solver slice P st
    let acc' : PRounds α := ⟨r, acc.witnesses ++ witnessedAt st.fuel r.candidates,
      acc.perRound ++ [(st, r.nodes, r.spent)]⟩
    if stop && r.exhaustive then acc' else searchPStages stop P sts acc'

/-- **R1.** The snapshot of a run over some stages is one round's result. -/
theorem searchPStages_last (stop : Bool) (P : Program α) :
    ∀ (sts : List PStage) (acc : PRounds α), sts ≠ [] →
      ∃ st ∈ sts, (searchPStages S solver slice stop P sts acc).last = roundP S solver slice P st
  | [], _, h => absurd rfl h
  | st :: sts, acc, _ => by
    simp only [searchPStages]
    split
    · exact ⟨st, List.mem_cons_self .., rfl⟩
    · cases sts with
      | nil => exact ⟨st, List.mem_cons_self .., rfl⟩
      | cons st' sts' =>
        obtain ⟨st'', hm, he⟩ := searchPStages_last stop P (st' :: sts') _ (fun h => nomatch h)
        exact ⟨st'', List.mem_cons_of_mem _ hm, he⟩

/-- **R2.** No stages: the snapshot is not exhaustive. -/
theorem searchPStages_nil (stop : Bool) (P : Program α) :
    (searchPStages S solver slice stop P [] PRounds.start).last.exhaustive = false := rfl

/-- **R3.** With `stop`, the snapshot is the first exhaustive round's. -/
theorem searchPStages_first (P : Program α) (st : PStage) (post : List PStage)
    (hst : (roundP S solver slice P st).exhaustive = true) :
    ∀ (pre : List PStage) (acc : PRounds α),
      (∀ st' ∈ pre, (roundP S solver slice P st').exhaustive = false) →
      (searchPStages S solver slice true P (pre ++ st :: post) acc).last =
        roundP S solver slice P st
  | [], acc, _ => by
    simp only [List.nil_append, searchPStages, Bool.true_and, hst, ite_true]
  | st' :: pre, acc, h => by
    simp only [List.cons_append, searchPStages, Bool.true_and]
    rw [ite_eq_right (by rw [h st' (List.mem_cons_self ..)]; exact Bool.false_ne_true)]
    exact searchPStages_first P st post hst pre _ (fun s hs => h s (List.mem_cons_of_mem _ hs))

omit [NonDet α] [Normalize α] in
theorem mem_witnessedAt {n m : Nat} {c : Candidate α} :
    ∀ {cs : List (Candidate α)}, (m, c) ∈ witnessedAt n cs →
      m = n ∧ c ∈ cs ∧ ∃ w, c.label = .witnessed w
  | [], h => by simp [witnessedAt] at h
  | c' :: cs, h => by
    cases hl : c'.label with
    | witnessed w =>
      simp only [witnessedAt, List.filterMap_cons, hl] at h
      rcases List.mem_cons.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨rfl, List.mem_cons_self .., w, hl⟩
      · obtain ⟨h1, h2, h3⟩ := mem_witnessedAt (cs := cs) h
        exact ⟨h1, List.mem_cons_of_mem _ h2, h3⟩
    | unresolved =>
      simp only [witnessedAt, List.filterMap_cons, hl] at h
      obtain ⟨h1, h2, h3⟩ := mem_witnessedAt (cs := cs) h
      exact ⟨h1, List.mem_cons_of_mem _ h2, h3⟩

/-- **R4.** Every witness of a run comes from the start or from one round, at that round's fuel,
as a witnessed candidate of it. -/
theorem searchPStages_witness (stop : Bool) (P : Program α) :
    ∀ (sts : List PStage) (acc : PRounds α) {n : Nat} {c : Candidate α},
      (n, c) ∈ (searchPStages S solver slice stop P sts acc).witnesses →
      (n, c) ∈ acc.witnesses ∨ ∃ st ∈ sts, st.fuel = n ∧
        c ∈ (roundP S solver slice P st).candidates ∧ ∃ w, c.label = .witnessed w
  | [], _, _, _, h => .inl h
  | st :: sts, acc, n, c, h => by
    simp only [searchPStages] at h
    have hstep : (n, c) ∈ acc.witnesses ++
          witnessedAt st.fuel (roundP S solver slice P st).candidates →
        (n, c) ∈ acc.witnesses ∨ ∃ st' ∈ st :: sts, st'.fuel = n ∧
          c ∈ (roundP S solver slice P st').candidates ∧ ∃ w, c.label = .witnessed w := by
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact .inl hm
      · obtain ⟨h1, h2, h3⟩ := mem_witnessedAt hm
        exact .inr ⟨st, List.mem_cons_self .., h1.symm, h2, h3⟩
    split at h
    · exact hstep h
    · rcases searchPStages_witness stop P sts _ h with h | ⟨st', hm, h1, h2, h3⟩
      · exact hstep h
      · exact .inr ⟨st', List.mem_cons_of_mem _ hm, h1, h2, h3⟩

/-- **Presence of witnesses.** Every witness of a run from the start is an answer of the program
at its fuel: one valuation holds for its branch, gives its value an instance, and gives that
instance as a value of the joint semantics. -/
theorem searchPStages_present (stop : Bool) (P : Program α)
    (hG : ∀ n, Simulates.Good [] (P n Supply.root)) (ht : ∀ n, TermTyping.Typed S (P n Supply.root))
    (sts : List PStage) {n : Nat} {c : Candidate α}
    (h : (n, c) ∈ (searchPStages S solver slice stop P sts PRounds.start).witnesses) :
    ∃ (σ : Valuation) (v : β), c.answer.branch.Holds S σ ∧ Instance σ c.answer.value v ∧
      BranchTerm.semA σ (P n Supply.root) = .value v := by
  rcases searchPStages_witness S solver slice stop P sts PRounds.start h with h | ⟨st, _, hf, hc, w, hw⟩
  · cases h
  · subst hf
    obtain ⟨σ, v, hH, hI⟩ := searchP_witnessed st.nodes (hG st.fuel) (ht st.fuel) hc hw
    exact ⟨σ, v, hH, hI, searchP_sound st.nodes (hG st.fuel) (ht st.fuel) hc hH hI⟩

/-- **R5.** The fuel a run hands to the solver is at most the credit of its stages. -/
theorem searchPStages_spent_le (stop : Bool) (P : Program α) :
    ∀ (sts : List PStage) (acc : PRounds α),
      natSum ((searchPStages S solver slice stop P sts acc).perRound.map (·.2.2)) ≤
        natSum (acc.perRound.map (·.2.2)) + natSum (sts.map (·.credit))
  | [], acc => by simp only [searchPStages, List.map_nil, natSum]; omega
  | st :: sts, acc => by
    have hr := searchP_spent_le (S := S) (solver := solver) (credit := st.credit) (slice := slice)
      (P st.fuel Supply.root) st.nodes
    have hone : natSum ((acc.perRound ++ [(st, (roundP S solver slice P st).nodes,
        (roundP S solver slice P st).spent)]).map (·.2.2)) =
        natSum (acc.perRound.map (·.2.2)) + (roundP S solver slice P st).spent := by
      rw [List.map_append, natSum_append]; simp only [List.map_cons, List.map_nil, natSum]; omega
    have hr' : (roundP S solver slice P st).spent ≤ st.credit := hr
    simp only [searchPStages, List.map_cons, natSum]
    split
    · show natSum ((acc.perRound ++ _).map (·.2.2)) ≤ _
      rw [hone]; omega
    · have := searchPStages_spent_le stop P sts ⟨roundP S solver slice P st,
        acc.witnesses ++ witnessedAt st.fuel (roundP S solver slice P st).candidates,
        acc.perRound ++ [(st, (roundP S solver slice P st).nodes,
          (roundP S solver slice P st).spent)]⟩
      simp only at this
      rw [hone] at this
      omega

/-- **R7, completeness of an exhaustive run.** For a refining program, good and typed at every
fuel, if a run ends with an exhaustive snapshot, the snapshot is the round of some stage, and every
solution of the program at that stage's fuel or any later fuel is covered by one of its
candidates. -/
theorem searchPStages_complete [ApproxOrder α] [LawfulBProbe α] (stop : Bool) (P : Refining α)
    (hG : ∀ n, Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root))
    (sts : List PStage) (acc : PRounds α)
    (hex : (searchPStages S solver slice stop P.run sts acc).last.exhaustive = true)
    (hne : sts ≠ []) :
    ∃ st ∈ sts, (searchPStages S solver slice stop P.run sts acc).last =
        roundP S solver slice P.run st ∧
      ∀ m, st.fuel ≤ m → ∀ {σ : Valuation} {v : β}, Coherent σ → WellTypedValuation S σ →
        BranchTerm.semA σ (P.run m Supply.root) = .value v →
        ∃ c ∈ (searchPStages S solver slice stop P.run sts acc).last.candidates,
          c.answer.branch.Holds S σ ∧ Instance σ c.answer.value v := by
  obtain ⟨st, hm, hl⟩ := searchPStages_last S solver slice stop P.run sts acc hne
  refine ⟨st, hm, hl, fun m hmle σ v hσ hs hv => ?_⟩
  rw [hl] at hex ⊢
  have hex' := hex
  simp only [PSearchResult.exhaustive, Flags.exhaustive, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_iff] at hex'
  obtain ⟨⟨⟨hnc, hbc⟩, _⟩, href⟩ := hex'
  exact searchP_covers_later S solver slice P hmle st.credit st.nodes (hG m) (ht m) hnc hbc href hσ
    hs hv

end Rounds

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.gbfs_stable' depends on axioms: [propext] -/
#guard_msgs in #print axioms gbfs_stable
/-- info: 'KicsLean.N.L.bprobe_approx' depends on axioms: [propext] -/
#guard_msgs in #print axioms N.L.bprobe_approx
/-- info: 'KicsLean.Bool.L.bprobe_approx' depends on axioms: [propext] -/
#guard_msgs in #print axioms Bool.L.bprobe_approx
/-- info: 'KicsLean.searchPStages_last' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms searchPStages_last
/-- info: 'KicsLean.searchPStages_first' depends on axioms: [propext] -/
#guard_msgs in #print axioms searchPStages_first
/-- info: 'KicsLean.searchPStages_witness' depends on axioms: [propext] -/
#guard_msgs in #print axioms searchPStages_witness
/-- info: 'KicsLean.searchPStages_nil' does not depend on any axioms -/
#guard_msgs in #print axioms searchPStages_nil
/-- info: 'KicsLean.searchP_stable' depends on axioms: [propext] -/
#guard_msgs in #print axioms searchP_stable
/-- info: 'KicsLean.searchP_covers_later' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchP_covers_later
/-- info: 'KicsLean.searchPStages_present' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchPStages_present
/-- info: 'KicsLean.searchPStages_spent_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchPStages_spent_le
/-- info: 'KicsLean.searchPStages_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchPStages_complete

end KicsLean
