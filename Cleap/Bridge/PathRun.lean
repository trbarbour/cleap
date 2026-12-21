import Cleap.Bridge.Statement
import Cleap.Meta.Capability
library_module bridge

/-!
# Cleap.Bridge.PathRun: the run theorem from path progress (step B5, B5.5)

doc/TASK-B5.md Y9, H7; REVIEW-B4-V4 §5. Step B4 stated `PathProgress`, a sufficient condition per
path shape for deriving coverage at a schedule, and left its use as the hypothesis of a general
run theorem to a later step. Here it is used.

* **The factoring** (Y9): `PathProgress` is the conjunction of `ResourceProgress` (eventual fuel and
  node growth, no store) and `LeafProgress` (the solver clause at a satisfiable non-empty store).
  A path whose leaf has an empty log needs the resource facts only (`run_witnessed_path`'s empty
  case).
* **One round** (`witnessed_of_derivation_solver`): `KicsLean.witnessed_of_derivation` with any
  solver that succeeds at every fuel from the leaf allowance, in place of the reference solver.
* **The run** (`run_witnessed_path`, late rounds; `run_stream_stop_path`, the stopping run) at any
  schedule with both facts. The stopping run keeps a separate argument for early exhaustive
  stopping, which needs no progress.
* **Coverage** (`coversObs_of_path`): the route of `coversObs_of_derivation` at such a schedule; the
  reference schedule is an instance (`coversObs_of_derivation'`), and the two starved schedules are
  not (`ResourceProgress.not_noNodes`, `ResourceProgress.not_frozenFuel`).

**What the statement fixes before the threshold.** The derivation (its fuel `n`, valuation, depth
`d`, leaf branch and value) and the leaf's store `Γ` are fixed, and the branching bound `A` is
common to every later term; only then is the stage threshold chosen, from `ResourceProgress` at
`(n, width A d)` and `LeafProgress` at `(A, d, slice, Γ)`. The same derivation is carried to every
later fuel (`JDerivation.refine`), so its store doesn't change with the stage. A transformation that
changed the store with the stage would not be covered: progress for each fixed store says nothing
about a sequence of stores.
-/

namespace Cleap.Bridge

open KicsLean Linear
open Cleap.Source (Val Ty)

/-- **Resource growth** (Y9): from some stage on, the fuel reaches any least fuel and the nodes any
width. No store, no solver. -/
def ResourceProgress (sch : ISchedule) : Prop :=
  ∀ n₀ w : Nat, ∃ J, ∀ j, J ≤ j → n₀ ≤ (sch.stage j).fuel ∧ w ≤ (sch.stage j).nodes

/-- **Progress of the solver along a leaf** (Y9): for a satisfiable non-empty store and a path
shape, from some stage on the solver finds a model at every fuel from the allowance that reaches
the leaf. -/
def LeafProgress (sch : ISchedule) : Prop :=
  ∀ (A d slice : Nat) (Γ : List Atom), 0 < A → Γ ≠ [] → (∃ ρ, Models ρ Γ) →
    ∃ J, ∀ j, J ≤ j → ∀ f, leafAllowance A d slice (sch.stage j).credit ≤ f →
      ∃ m, (solve (sch.solver j) f Γ).findSome? Leaf.modelOf = some m

theorem width_one : ∀ d, width 1 d = d + 1
  | 0 => rfl
  | d + 1 => by simp only [width, width_one d, Nat.one_mul]; omega

/-- A trivial satisfiable non-empty store. -/
theorem trivial_store : ∃ ρ, Models ρ [.le ⟨[], 0⟩] :=
  ⟨fun _ => 0, Models.singleton.mpr (by decide)⟩

/-- **The factoring** (Y9): path progress is resource growth and progress of the solver. -/
theorem PathProgress.iff (sch : ISchedule) :
    PathProgress sch ↔ ResourceProgress sch ∧ LeafProgress sch := by
  constructor
  · intro h
    refine ⟨fun n₀ w => ?_, fun A d slice Γ hA hΓ hm => ?_⟩
    · obtain ⟨J, hJ⟩ := h n₀ 1 w 0 [.le ⟨[], 0⟩] (by decide) (by simp) trivial_store
      refine ⟨J, fun j hj => ⟨(hJ j hj).1, ?_⟩⟩
      have := (hJ j hj).2.1
      rw [width_one] at this
      omega
    · obtain ⟨J, hJ⟩ := h 0 A d slice Γ hA hΓ hm
      exact ⟨J, fun j hj => (hJ j hj).2.2⟩
  · rintro ⟨hR, hL⟩ n₀ A d slice Γ hA hΓ hm
    obtain ⟨J₁, h₁⟩ := hR n₀ (width A d)
    obtain ⟨J₂, h₂⟩ := hL A d slice Γ hA hΓ hm
    exact ⟨max J₁ J₂, fun j hj => ⟨(h₁ j (by omega)).1, (h₁ j (by omega)).2,
      h₂ j (by omega)⟩⟩

/-- **The starved schedules fail resource growth** (H7): without nodes, the width 1 is never
reached. -/
theorem ResourceProgress.not_noNodes (sch : ISchedule) :
    ¬ ResourceProgress (ISchedule.noNodes sch) := by
  intro h
  obtain ⟨J, hJ⟩ := h 0 1
  have := (hJ J (Nat.le_refl _)).2
  simp [ISchedule.noNodes] at this

/-- With program fuel frozen at 0, the fuel 1 is never reached. -/
theorem ResourceProgress.not_frozenFuel (sch : ISchedule) :
    ¬ ResourceProgress (ISchedule.frozenFuel sch) := by
  intro h
  obtain ⟨J, hJ⟩ := h 1 0
  have := (hJ J (Nat.le_refl _)).1
  simp [ISchedule.frozenFuel] at this

/-- **The reference schedule as an instance** (H7). -/
theorem ResourceProgress.ref (closer : List Atom → Option Comb) :
    ResourceProgress (refSchedule closer) :=
  ((PathProgress.iff _).mp (PathProgress.ref closer)).1

theorem LeafProgress.ref (closer : List Atom → Option Comb) :
    LeafProgress (refSchedule closer) :=
  ((PathProgress.iff _).mp (PathProgress.ref closer)).2

section Run

variable {α β : Type} [NonDet α] [Normalize α] [ApproxOrder α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] [LawfulBProbe α] (S : TypingCtx)

omit [ApproxOrder α] [LawfulBProbe α] in
/-- **One round, any solver** (H5 of step K2 generalised): a joint derivation of depth `d` under
branching bound `A`, whose leaf has the exact store `E` and a non-empty log, is witnessed in a
round whose node budget is at least `width A d` and whose solver finds a model of the leaf's store
at every fuel from the allowance `leafAllowance A d slice credit` (delivery's lower bound). -/
theorem witnessed_of_derivation_solver (solver : List Atom → Verdict) (slice : Nat) {t : α}
    {σ : Valuation} {A d : Nat} (hA : BBranching S t A) {b : Branch} {v : α}
    (hD : JDerivation S t σ d b v) (hne : b.log.isEmpty = false) {E : ExactStore}
    (hE : exactStore S b.map b.clog.cols = some E) (credit : Nat) {budget : Nat}
    (hb : width A d ≤ budget)
    (hs : ∀ f, leafAllowance A d slice credit ≤ f →
      ∃ m, (solve solver f (E.atoms ++ b.clog.toAtoms)).findSome? Leaf.modelOf = some m) :
    ∃ m, ⟨⟨v, b⟩, .witnessed m⟩ ∈ (searchP S solver credit slice t budget).candidates ∧
      b.Holds S σ := by
  obtain ⟨k, mc, hx, hp, hmd⟩ := local_discovery S solver slice t hA hD credit hb
  have hk : leafAllowance A d slice credit ≤ k := by
    have hd := delivery S solver slice t hp
    simp only at hd
    have : mc * slice ≤ d * slice := Nat.mul_le_mul_right _ hmd
    simp only [leafAllowance]
    omega
  obtain ⟨m, hm⟩ := hs k hk
  refine ⟨b.log.expand b.map m, mem_searchP_of solver slice hx ?_, hD.1.holds_end⟩
  unfold leafLabel
  rw [if_neg (by rw [hne]; exact Bool.false_ne_true), hE]
  simp only
  rw [if_neg (by rw [all_closed_false_of_model hm]; exact Bool.false_ne_true), hm]

/-- A non-empty log gives a non-empty store. -/
theorem store_ne_nil {b : Branch} (hne : b.log.isEmpty = false) (E : ExactStore) :
    E.atoms ++ b.clog.toAtoms ≠ [] := by
  intro h
  have h2 := (List.append_eq_nil_iff.mp h).2
  simp only [AtomLog.toAtoms, Branch.clog, AtomLog.canonize, List.map_map, List.map_eq_nil_iff] at h2
  rw [h2] at hne
  cases hne

/-- **H7, late rounds**: at any schedule with resource growth and progress of the solver, a joint
derivation is witnessed in every round from some stage on, its leaf's log empty or not. The empty
log needs `ResourceProgress` only. The derivation and its store are fixed before the stage. -/
theorem run_witnessed_path (sch : ISchedule) (hR : ResourceProgress sch)
    (slice : Nat) (P : Refining α) {n : Nat} {σ : Valuation} {A d : Nat}
    (hA : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) A)
    {b : Branch} {v : α} (hD : JDerivation S (P.run n Supply.root) σ d b v)
    (hL : b.log.isEmpty = false → LeafProgress sch) :
    ∃ J, ∀ j, J ≤ j → ∃ m, ⟨⟨v, b⟩, .witnessed m⟩ ∈
      (roundI S slice sch P.run j).candidates ∧ b.Holds S σ := by
  -- A positive branching bound: `max A 1` bounds whatever `A` bounds.
  have hA' : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) (max A 1) :=
    fun m hm br => Nat.le_trans (hA m hm br) (Nat.le_max_left _ _)
  obtain ⟨J₁, h₁⟩ := hR n (width (max A 1) d)
  cases he : b.log.isEmpty with
  | true =>
    refine ⟨J₁, fun j hj => ⟨[], ?_⟩⟩
    obtain ⟨hf, hb⟩ := h₁ j hj
    exact witnessed_of_derivation_empty S (sch.solver j) slice (hA' _ hf) (hD.refine S P hf) he
      (sch.stage j).credit hb
  | false =>
    obtain ⟨E, hE⟩ := Linear.exactStore_of_valid (JPath.valid_end S hD.1)
    obtain ⟨J₂, h₂⟩ := hL he (max A 1) d slice (E.atoms ++ b.clog.toAtoms) (by omega)
      (store_ne_nil he E) ⟨_, hD.1.holds_end.storeModel (JPath.valid_end S hD.1) hE⟩
    refine ⟨max J₁ J₂, fun j hj => ?_⟩
    obtain ⟨hf, hb⟩ := h₁ j (by omega)
    exact witnessed_of_derivation_solver S (sch.solver j) slice (hA' _ hf)
      (hD.refine S P hf) he hE (sch.stage j).credit hb (h₂ j (by omega))

/-- **H7, the stopping run**: with stopping on, every run of indices `0 … k` from some `k` on has
the derivation's leaf witnessed in its stream at an index from the threshold on, or ended at an
exhaustive snapshot that covers every instance of the derivation's value. The exhaustive case is
the separate argument for early stopping (completeness of an exhaustive round, `searchP_covers_later`),
which needs no progress. -/
theorem run_stream_stop_path (sch : ISchedule) (hR : ResourceProgress sch) (slice : Nat) (P : Refining α)
    (hG : ∀ n, Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root)) {n : Nat}
    {σ : Valuation} {A d : Nat} (hA : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) A)
    {b : Branch} {v : α} (hD : JDerivation S (P.run n Supply.root) σ d b v)
    (hL : b.log.isEmpty = false → LeafProgress sch) :
    ∃ J, ∀ k, J ≤ k →
      let R := searchIStages S slice sch true P.run (List.range (k + 1)) IRounds.start
      (∃ j m, J ≤ j ∧ j ≤ k ∧ (j, (sch.stage j).fuel, ⟨⟨v, b⟩, .witnessed m⟩) ∈ R.witnesses) ∨
      (R.last.exhaustive = true ∧ ∀ w : β, Instance σ v w →
        ∃ c ∈ R.last.candidates, c.answer.branch.Holds S σ ∧ Instance σ c.answer.value w ∧
          ∃ m, c.label = .witnessed m) := by
  obtain ⟨J, hJ⟩ := run_witnessed_path S sch hR slice P hA hD hL
  refine ⟨J, fun k hk => ?_⟩
  obtain ⟨m, hm, -⟩ := hJ J (Nat.le_refl _)
  rcases searchIStages_of_round_stop S slice sch P.run (List.range (k + 1))
      IRounds.start (List.mem_range.mpr (Nat.lt_succ_of_le hk)) hm rfl with h | hx
  · exact .inl ⟨J, m, Nat.le_refl _, hk, h⟩
  · refine .inr ⟨hx, fun w hI => ?_⟩
    obtain ⟨j₀, -, hl⟩ := searchIStages_last S slice sch true P.run
      (List.range (k + 1)) IRounds.start (List.ne_nil_of_mem (List.mem_range.mpr (Nat.zero_lt_succ k)))
    have hx' := hx
    rw [hl] at hx' ⊢
    let M := max n (sch.stage j₀).fuel
    have hD' := hD.refine S P (Nat.le_max_left n (sch.stage j₀).fuel)
    have hH := hD'.1.holds_end
    have hV := JPath.valid_end S hD'.1
    have hsol : BranchTerm.semA σ (P.run M Supply.root) = .value w :=
      branch_sound (hG M) hV hD'.2 hH hI
    have hxe := hx'
    simp only [roundI, PSearchResult.exhaustive, Flags.exhaustive, Bool.and_eq_true,
      Bool.not_eq_true', List.isEmpty_iff] at hxe
    obtain ⟨⟨⟨hnc, hbc⟩, _⟩, href⟩ := hxe
    obtain ⟨c, hc, hcH, hcI⟩ := searchP_covers_later S (sch.solver j₀) slice P
      (Nat.le_max_right n (sch.stage j₀).fuel) (sch.stage j₀).credit (sch.stage j₀).nodes
      (hG M) (ht M) hnc hbc href hH.coherent hH.wellTyped hsol
    exact ⟨c, hc, hcH, hcI, searchP_exhaustive hx' c hc⟩

/-- **Coverage of one observation from a derivation, at any schedule with resource growth**, and
with progress of the solver only where the leaf's log is non-empty (Y9: an empty log needs
`ResourceProgress` alone, whatever the solver). -/
theorem coversObs_of_run {a : Ty} (sch : ISchedule) (hR : ResourceProgress sch) (P : Refining α)
    (hG : ∀ n, Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root)) {view : Valuation → β → Option (Val a)}
    {v : Val a} {n : Nat} {σ : Valuation} {A d : Nat}
    (hA : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) A) {br : Branch} {t : α}
    (hD : JDerivation S (P.run n Supply.root) σ d br t)
    (hL : br.log.isEmpty = false → LeafProgress sch) {w : β} (hI : Instance σ t w)
    (hw : view σ w = some v) : CoversObs S sch P.run view v := by
  intro slice
  refine ⟨σ, ?_, ?_⟩
  · obtain ⟨J, hJ⟩ := run_witnessed_path S sch hR slice P hA hD hL
    refine ⟨J, fun j hj => ?_⟩
    obtain ⟨m, hm, hH⟩ := hJ j hj
    exact ⟨_, hm, ⟨m, rfl⟩, hH, w, hI, hw⟩
  · obtain ⟨J, hJ⟩ := run_stream_stop_path S sch hR slice P hG ht hA hD hL
    refine ⟨J, fun k hk => ?_⟩
    rcases hJ k hk with ⟨j, m, hj, hjk, hm⟩ | ⟨hx, hc⟩
    · exact .inl ⟨j, _, hj, hjk, hm, ⟨m, rfl⟩, hD.1.holds_end, w, hI, hw⟩
    · obtain ⟨c, hc, hH, hI', m, hl⟩ := hc w hI
      exact .inr ⟨hx, c, hc, ⟨m, hl⟩, hH, w, hI', hw⟩

/-- **Coverage of one observation from a derivation, at any schedule with path progress**: the
route of `coversObs_of_derivation`, with `PathProgress` for the reference schedule. -/
theorem coversObs_of_path {a : Ty} (sch : ISchedule) (hp : PathProgress sch) (P : Refining α)
    (hG : ∀ n, Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root)) {view : Valuation → β → Option (Val a)}
    {v : Val a} {n : Nat} {σ : Valuation} {A d : Nat}
    (hA : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) A) {br : Branch} {t : α}
    (hD : JDerivation S (P.run n Supply.root) σ d br t) {w : β} (hI : Instance σ t w)
    (hw : view σ w = some v) : CoversObs S sch P.run view v :=
  let h := (PathProgress.iff sch).mp hp
  coversObs_of_run S sch h.1 P hG ht hA hD (fun _ => h.2) hI hw

/-- **The empty log at any solver**: a derivation whose leaf posted nothing covers its observation
at every schedule with resource growth, including one whose solver never finds a model. -/
theorem coversObs_of_empty_log {a : Ty} (sch : ISchedule) (hR : ResourceProgress sch)
    (P : Refining α) (hG : ∀ n, Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root)) {view : Valuation → β → Option (Val a)}
    {v : Val a} {n : Nat} {σ : Valuation} {A d : Nat}
    (hA : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) A) {br : Branch} {t : α}
    (hD : JDerivation S (P.run n Supply.root) σ d br t) (he : br.log.isEmpty = true) {w : β}
    (hI : Instance σ t w) (hw : view σ w = some v) : CoversObs S sch P.run view v :=
  coversObs_of_run S sch hR P hG ht hA hD (fun h => absurd (he.symm.trans h) Bool.noConfusion) hI hw

/-- **The reference schedule as an instance** (H7): `coversObs_of_derivation` again, through the
general route. -/
theorem coversObs_of_derivation' {a : Ty} (closer : List Atom → Option Comb) (P : Refining α)
    (hG : ∀ n, Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root)) {view : Valuation → β → Option (Val a)}
    {v : Val a} {n : Nat} {σ : Valuation} {A d : Nat}
    (hA : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) A) {br : Branch} {t : α}
    (hD : JDerivation S (P.run n Supply.root) σ d br t) {w : β} (hI : Instance σ t w)
    (hw : view σ w = some v) : CoversObs S (refSchedule closer) P.run view v :=
  coversObs_of_path S _ (PathProgress.ref closer) P hG ht hA hD hI hw

end Run

/-! ## The old schedule law is neither sufficient nor necessary (step B6, H1)

`wrapS sch` keeps `sch`'s stages and answers unknown on the empty store, `sch`'s solver elsewhere.
Every recursive call of `solveW` is on a non-empty store, so on a non-empty store the wrapped solver
behaves as `sch`'s: path progress is kept. `SchedProgress` quantifies over the empty store, which is
satisfiable and never witnessed by the wrapped solver: it fails. With step B4's starved schedules
(`ISchedule.noNodes`, `ISchedule.frozenFuel`), which keep `SchedProgress` and fail path progress,
the old law is neither sufficient nor necessary for derived coverage, and it is retired as a
condition (Y9 of doc/TASK-B6.md). -/

/-- The schedule `sch` with a solver that answers unknown on the empty store (H1). -/
def wrapS (sch : ISchedule) : ISchedule :=
  ⟨sch.stage, fun j Γ => if Γ.isEmpty then .unknown else sch.solver j Γ⟩

/-- On a non-empty store, the driver of the wrapped solver is the driver of `sch`'s. -/
theorem solveW_wrap (sch : ISchedule) (j : Nat) :
    ∀ (d b : Nat) (Γ : List Atom), Γ ≠ [] →
      solveW ((wrapS sch).solver j) d b Γ = solveW (sch.solver j) d b Γ
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, _ => rfl
  | d + 1, b + 1, Γ, hΓ => by
    have hs : (wrapS sch).solver j Γ = sch.solver j Γ := by
      simp only [wrapS]
      rw [if_neg (by cases Γ with | nil => exact absurd rfl hΓ | cons => simp)]
    simp only [solveW, hs]
    split
    · rw [solveW_wrap sch j d b _ (List.cons_ne_nil _ _)]
    · rw [solveW_wrap sch j d b _ (List.cons_ne_nil _ _),
        solveW_wrap sch j d _ _ (List.cons_ne_nil _ _)]
    all_goals rfl

/-- **H1, first half**: path progress survives the wrapping. -/
theorem path_wrap {sch : ISchedule} (h : PathProgress sch) : PathProgress (wrapS sch) := by
  intro n₀ A d slice Γ hA hΓ hm
  obtain ⟨J, hJ⟩ := h n₀ A d slice Γ hA hΓ hm
  refine ⟨J, fun j hj => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hJ j hj
  refine ⟨h1, h2, fun f hf => ?_⟩
  obtain ⟨m, hm⟩ := h3 f hf
  exact ⟨m, by simp only [solve] at hm ⊢; rw [solveW_wrap sch j f f Γ hΓ]; exact hm⟩

/-- **H1, second half**: the old law fails for every wrapped schedule. -/
theorem not_sched_wrap (sch : ISchedule) : ¬ SchedProgress (wrapS sch) := by
  intro h
  obtain ⟨J, hJ⟩ := h [] ⟨fun _ => 0, by simp [Linear.Models]⟩
  obtain ⟨m, hm⟩ := hJ J (Nat.le_refl _)
  revert hm
  generalize ((wrapS sch).stage J).credit = f
  cases f with
  | zero => simp [solve, solveW, List.findSome?, Leaf.modelOf]
  | succ f => simp [solve, solveW, wrapS, List.findSome?, Leaf.modelOf]

/-- **H1, the pinned instance**: the default schedule, wrapped, has path progress and fails the
old law. -/
theorem default_wrap :
    PathProgress (wrapS Cleap.Bridge.defaultSchedule) ∧
      ¬ SchedProgress (wrapS Cleap.Bridge.defaultSchedule) :=
  ⟨path_wrap (PathProgress.ref _), not_sched_wrap _⟩

/-! ## A term without atoms has empty logs (step B6, Y9, H4)

A query whose program never posts an atom has an empty log on every path, so its derived coverage
needs `ResourceProgress` alone. -/

section NoAtom

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] (S : TypingCtx)

/-- On a term without atoms, every child of a branch keeps its log. -/
theorem bchildren_log_noAtom {t : α} (hN : BranchTerm.NoAtom t) {b b₁ : Branch}
    (h : b₁ ∈ bchildren S b (BranchProbe.bprobe b t)) : b₁.log = b.log := by
  rw [BranchTerm.noAtom_bprobe b hN] at h
  cases hp : Normalize.probe b.map t <;> rw [hp] at h <;>
    simp only [BProbe.lift, bchildren, List.not_mem_nil, List.mem_singleton, List.mem_map] at h
  · obtain ⟨D, -, rfl⟩ := h; rfl
  · subst h; rfl

/-- **Every path of a term without atoms keeps the log of its start.** -/
theorem JPath.log_noAtom {t : α} (hN : BranchTerm.NoAtom t) {σ : Valuation} {b b' : Branch}
    {d : Nat} (h : JPath S t σ b d b') : b'.log = b.log := by
  induction h with
  | nil => rfl
  | step _ _ hc _ ih => exact ih.trans (bchildren_log_noAtom S hN hc)

/-- A derivation of a term without atoms ends at an empty log. -/
theorem JDerivation.log_noAtom {t : α} (hN : BranchTerm.NoAtom t) {σ : Valuation} {d : Nat}
    {b : Branch} {v : α} (h : JDerivation S t σ d b v) : b.log.isEmpty = true := by
  rw [JPath.log_noAtom S hN h.1]; rfl

end NoAtom

/-! ## Schedule evidence of the default schedule (step B6, Y9)

Registered with the schedule (`@[logic_schedule_fact]`), so that derived coverage at the default
finds it as it finds a custom schedule's. -/

/-- Resource growth of the default schedule. -/
theorem defaultSchedule_resource : ResourceProgress Cleap.Bridge.defaultSchedule :=
  ResourceProgress.ref _

/-- Progress of the default schedule's solver along a leaf. -/
theorem defaultSchedule_leaf : LeafProgress Cleap.Bridge.defaultSchedule :=
  LeafProgress.ref _

attribute [logic_schedule_fact] defaultSchedule_resource defaultSchedule_leaf

/-! ## Transfer of schedule evidence (step B7, B7.3, Y3)

Evidence registered for one schedule carries to another only along the comparisons below. Growth of
resources needs nothing but the stages: a schedule whose fuel and nodes eventually dominate, stage
by stage, those of a schedule that grows grows too (H1). Progress of the solver along a leaf needs
more than credit: the second schedule's solver must succeed wherever the first one's does, at
corresponding stages (`SolverCarries`; the same solver is the instance `SolverCarries.refl`), with at
least the credit, hence at least the leaf allowance (H2). Credit alone is not enough: the
always-unknown solver with twice the default's credit is the pinned counterexample
(`Cleap.Bridge.B7Tests.unknownDoubled`, H3). -/

/-- **Eventual domination in fuel and nodes**: from some index on, each stage of `sch'` has at least
the fuel and the nodes of the same stage of `sch`. -/
def EventuallyDominates (sch sch' : ISchedule) : Prop :=
  ∃ J₀, ∀ j, J₀ ≤ j → (sch.stage j).fuel ≤ (sch'.stage j).fuel ∧
    (sch.stage j).nodes ≤ (sch'.stage j).nodes

/-- **H1. Growth of resources transfers** to a schedule that eventually dominates one that has it. -/
theorem ResourceProgress.mono {sch sch' : ISchedule} (h : ResourceProgress sch)
    (hd : EventuallyDominates sch sch') : ResourceProgress sch' := by
  intro n₀ w
  obtain ⟨J, hJ⟩ := h n₀ w
  obtain ⟨J₀, hJ₀⟩ := hd
  refine ⟨max J J₀, fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := hJ j (by omega)
  obtain ⟨d1, d2⟩ := hJ₀ j (by omega)
  exact ⟨Nat.le_trans h1 d1, Nat.le_trans h2 d2⟩

/-- **A solver carries success to another**: at every fuel and store where the first driver finds a
model, so does the second (possibly another model). -/
def SolverCarries (s s' : List Atom → Verdict) : Prop :=
  ∀ (f : Nat) (Γ : List Atom) (m : List Int), (solve s f Γ).findSome? Leaf.modelOf = some m →
    ∃ m', (solve s' f Γ).findSome? Leaf.modelOf = some m'

/-- The same solver carries its own success. -/
theorem SolverCarries.refl (s : List Atom → Verdict) : SolverCarries s s :=
  fun _ _ m h => ⟨m, h⟩

/-- The leaf allowance grows with the credit. -/
theorem leafAllowance_mono (A d slice : Nat) {c c' : Nat} (h : c ≤ c') :
    leafAllowance A d slice c ≤ leafAllowance A d slice c' :=
  Nat.sub_le_sub_right (Nat.div_le_div_right h) _

/-- **H2, the general form.** Leaf progress transfers to a schedule that, from some index on, has at
each stage at least the credit of `sch` (so at least its leaf allowance) and a solver that carries
the success of `sch`'s solver at that stage. -/
theorem LeafProgress.transfer {sch sch' : ISchedule} (h : LeafProgress sch) (J₀ : Nat)
    (hc : ∀ j, J₀ ≤ j → (sch.stage j).credit ≤ (sch'.stage j).credit)
    (hs : ∀ j, J₀ ≤ j → SolverCarries (sch.solver j) (sch'.solver j)) : LeafProgress sch' := by
  intro A d slice Γ hA hΓ hm
  obtain ⟨J, hJ⟩ := h A d slice Γ hA hΓ hm
  refine ⟨max J J₀, fun j hj f hf => ?_⟩
  obtain ⟨m, hm'⟩ := hJ j (by omega) f
    (Nat.le_trans (leafAllowance_mono A d slice (hc j (by omega))) hf)
  exact hs j (by omega) f Γ m hm'

/-- **H2.** Leaf progress transfers to a schedule with the same solver at corresponding stages and
at least the credit, from some index on. -/
theorem LeafProgress.mono_sameSolver {sch sch' : ISchedule} (h : LeafProgress sch) (J₀ : Nat)
    (hc : ∀ j, J₀ ≤ j → (sch.stage j).credit ≤ (sch'.stage j).credit)
    (hs : ∀ j, J₀ ≤ j → sch'.solver j = sch.solver j) : LeafProgress sch' :=
  h.transfer J₀ hc fun j hj => by rw [hs j hj]; exact SolverCarries.refl _

/-! ## Pins -/

/-- info: 'Cleap.Bridge.PathProgress.iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PathProgress.iff
/-- info: 'Cleap.Bridge.run_witnessed_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms run_witnessed_path
/-- info: 'Cleap.Bridge.run_stream_stop_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms run_stream_stop_path
/-- info: 'Cleap.Bridge.coversObs_of_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms coversObs_of_path
/-- info: 'Cleap.Bridge.coversObs_of_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms coversObs_of_run
/-- info: 'Cleap.Bridge.coversObs_of_empty_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms coversObs_of_empty_log
/-- info: 'Cleap.Bridge.path_wrap' depends on axioms: [propext] -/
#guard_msgs in #print axioms path_wrap
/-- info: 'Cleap.Bridge.not_sched_wrap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms not_sched_wrap
/-- info: 'Cleap.Bridge.default_wrap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms default_wrap
/-- info: 'Cleap.Bridge.JDerivation.log_noAtom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JDerivation.log_noAtom
/-- info: 'Cleap.Bridge.ResourceProgress.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ResourceProgress.mono
/-- info: 'Cleap.Bridge.LeafProgress.transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LeafProgress.transfer
/-- info: 'Cleap.Bridge.LeafProgress.mono_sameSolver' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LeafProgress.mono_sameSolver

end Cleap.Bridge
