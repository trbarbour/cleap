import KicsLean.BranchDelivery
theorem CleapLibraryModule.KicsLean.SolverProgress.runtime : True := trivial

/-!
# KicsLean.SolverProgress: solver progress as a hypothesis, and its negative control (K1.2)

doc/TASK-K1.md, C4, C5. L19 separates three notions: the search **reaches** a candidate, the
candidate **covers** a solution, and the solver returns a checked **witness**. Reaching and
covering follow from growth of fuel and nodes (`searchPStages_complete`); credit at the leaf
follows from growth of credit (`delivery_stage`). The witness also needs the solver to progress:

* `Progress solver`: every satisfiable store gets a checked model from some fuel on. A
  hypothesis, proved for no solver here.
* **K4** (`leafLabel_witnessed`, `searchP_witnessed_of_progress`, `witnessed_on_path`): under
  `Progress`, a branch whose store is satisfiable (as it is when a coherent valuation satisfies
  its map and makes its log true, `satisfiable_of_true`) is witnessed once its leaf fuel reaches
  the solver's threshold; with the delivery bound, from an explicit stage on.
* **K5** (`unknown_unresolved`, `unknown_empty_log`): the solver that always answers unknown
  never witnesses a branch with a non-empty log, at any credit, while an atom-free answer is
  still witnessed without it. So `Progress` cannot be dropped.
-/

namespace KicsLean

open Linear

/-! ## Progress -/

/-- **`Progress solver`**: every satisfiable list of atoms gets a checked model from some fuel on
(C4). -/
def Progress (solver : List Atom → Verdict) : Prop :=
  ∀ Γ : List Atom, (∃ ρ, Linear.Models ρ Γ) →
    ∃ f₀, ∀ f, f₀ ≤ f → ∃ m, (solve solver f Γ).findSome? Leaf.modelOf = some m

theorem all_closed_false_of_model : ∀ {ls : List Leaf} {m : List Int},
    ls.findSome? Leaf.modelOf = some m → ls.all Leaf.isClosed = false
  | [], _, h => nomatch h
  | l :: ls, m, h => by
    cases l with
    | closed =>
      show (true && ls.all Leaf.isClosed) = false
      exact all_closed_false_of_model (ls := ls) h
    | model m' Γ => rfl
    | unresolved Γ => rfl

variable {S : TypingCtx}

/-- A branch whose map a coherent valuation satisfies and whose log it makes true has a
satisfiable store (as in `closed_no_truth`). -/
theorem satisfiable_of_true {D : DecisionMap} {A : AtomLog} {E : ExactStore}
    (hE : exactStore S D A.cols = some E) {σ : Valuation} (hσ : Coherent σ) (hD : σ ⊨ D)
    (hA : A.AllTrue σ) : ∃ ρ, Linear.Models ρ (E.atoms ++ A.toAtoms) := by
  obtain ⟨hN, hM⟩ := AtomLog.true_iff.mp hA
  obtain ⟨hm, hagree⟩ := exactStore_sound hσ hD hN hE
  exact ⟨_, models_append.mpr ⟨hm, (models_congr A.atomsWithin hagree).mpr hM⟩⟩

/-- **K4 at the leaf.** Under `Progress`, a branch with a non-empty log and a satisfiable store is
witnessed from some leaf fuel on. -/
theorem leafLabel_witnessed {solver : List Atom → Verdict} (hP : Progress solver) {b : Branch}
    (hne : b.log.isEmpty = false) {E : ExactStore} (hE : exactStore S b.map b.clog.cols = some E)
    (hsat : ∃ ρ, Linear.Models ρ (E.atoms ++ b.clog.toAtoms)) :
    ∃ f₀, ∀ k, f₀ ≤ k → ∃ m, leafLabel S solver k b = some (.witnessed m) := by
  obtain ⟨f₀, hf⟩ := hP _ hsat
  refine ⟨f₀, fun k hk => ?_⟩
  obtain ⟨m, hm⟩ := hf k hk
  refine ⟨b.log.expand b.map m, ?_⟩
  unfold leafLabel
  rw [ite_eq_right (by rw [hne]; exact Bool.false_ne_true), hE]
  simp only
  rw [ite_eq_right (by rw [all_closed_false_of_model hm]; exact Bool.false_ne_true), hm]

section Round

variable {α : Type} [NonDet α] [Normalize α] {β : Type} [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β] (solver : List Atom → Verdict)
  (slice : Nat)

/-- An answer of the pruned search with a label is a candidate of the round. -/
theorem mem_searchP_of {t : α} {credit budget : Nat} {a : BAnswer α} {k : Nat}
    (hx : (a, k) ∈ (pbfs S solver slice t credit budget).answers) {l : BLabel}
    (hl : leafLabel S solver k a.branch = some l) :
    ⟨a, l⟩ ∈ (searchP S solver credit slice t budget).candidates := by
  simp only [searchP, List.mem_filterMap, List.mem_reverse]
  exact ⟨(a, k), hx, by rw [hl]; rfl⟩

/-- **K4 in a round.** Under `Progress`, an answer of the round on such a branch is a witnessed
candidate once its leaf fuel reaches the threshold. -/
theorem searchP_witnessed_of_progress (hP : Progress solver) {b : Branch}
    (hne : b.log.isEmpty = false) {E : ExactStore} (hE : exactStore S b.map b.clog.cols = some E)
    (hsat : ∃ ρ, Linear.Models ρ (E.atoms ++ b.clog.toAtoms)) :
    ∃ f₀, ∀ (t : α) (credit budget : Nat) (v : α) (k : Nat),
      (⟨v, b⟩, k) ∈ (pbfs S solver slice t credit budget).answers → f₀ ≤ k →
      ∃ m, ⟨⟨v, b⟩, .witnessed m⟩ ∈ (searchP S solver credit slice t budget).candidates := by
  obtain ⟨f₀, hf⟩ := leafLabel_witnessed hP hne hE hsat
  refine ⟨f₀, fun t credit budget v k hx hk => ?_⟩
  obtain ⟨m, hm⟩ := hf k hk
  exact ⟨m, mem_searchP_of solver slice hx hm⟩

/-- **K4 with delivery.** Under `Progress`, a branch at the end of a credit path of depth `d`
(at most `A` children per step, `m` charges) from the root of stage `j` is witnessed, once
answered, at every stage whose credit is at least `(f₀ + m * slice) * A ^ d`. -/
theorem witnessed_on_path (hP : Progress solver) {b : Branch}
    (hne : b.log.isEmpty = false) {E : ExactStore} (hE : exactStore S b.map b.clog.cols = some E)
    (hsat : ∃ ρ, Linear.Models ρ (E.atoms ++ b.clog.toAtoms)) :
    ∃ f₀, ∀ (t : α) (cbase j budget A d mc k : Nat) (v : α),
      CreditPath S solver slice t A (Branch.root, cbase * 2 ^ j) (b, k) d mc →
      (f₀ + mc * slice) * A ^ d ≤ cbase * 2 ^ j →
      (⟨v, b⟩, k) ∈ (pbfs S solver slice t (cbase * 2 ^ j) budget).answers →
      ∃ m, ⟨⟨v, b⟩, .witnessed m⟩ ∈ (searchP S solver (cbase * 2 ^ j) slice t budget).candidates := by
  obtain ⟨f₀, hf⟩ := searchP_witnessed_of_progress solver slice (α := α) hP hne hE hsat
  exact ⟨f₀, fun t cbase j budget A d mc k v hp hj hx =>
    hf t _ budget v k hx (delivery_stage S solver slice t hp hj)⟩

end Round

/-! ## K5: the solver that knows nothing -/

/-- The solver that always answers unknown. -/
def unknownSolver : List Atom → Verdict := fun _ => .unknown

theorem solveW_unknown : ∀ (d b : Nat) (Γ : List Atom),
    (solveW unknownSolver d b Γ).1 = [.unresolved Γ]
  | 0, _, _ => rfl
  | _ + 1, 0, _ => rfl
  | _ + 1, _ + 1, _ => rfl

theorem leafLabel_unknown {k : Nat} {b : Branch} (hne : b.log.isEmpty = false) :
    leafLabel S unknownSolver k b = some .unresolved := by
  unfold leafLabel
  rw [ite_eq_right (by rw [hne]; exact Bool.false_ne_true)]
  cases exactStore S b.map b.clog.cols with
  | none => rfl
  | some E =>
    simp only [solve, solveW_unknown]
    rfl

section Unknown

variable {α : Type} [NonDet α] [Normalize α] {β : Type} [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β] (slice : Nat)

/-- **K5.** Under the unknown solver, every candidate whose branch has a non-empty log is
unresolved, at every credit (so at every stage of a run). -/
theorem unknown_unresolved {t : α} {credit budget : Nat} {c : Candidate α}
    (hc : c ∈ (searchP S unknownSolver credit slice t budget).candidates)
    (hne : c.answer.branch.log.isEmpty = false) : c.label = .unresolved := by
  obtain ⟨k, -, hl⟩ := mem_searchP hc
  rw [leafLabel_unknown hne] at hl
  exact (Option.some.inj hl).symm

/-- **K5, the atom-free side.** An answer with an empty log is witnessed by the empty model,
without the solver. -/
theorem unknown_empty_log {t : α} {credit budget : Nat} {c : Candidate α}
    (hc : c ∈ (searchP S unknownSolver credit slice t budget).candidates)
    (he : c.answer.branch.log.isEmpty = true) : c.label = .witnessed [] := by
  obtain ⟨k, -, hl⟩ := mem_searchP hc
  unfold leafLabel at hl
  rw [ite_eq_left he] at hl
  exact (Option.some.inj hl).symm

end Unknown

/-! ## Pins -/

/-- info: 'KicsLean.leafLabel_witnessed' does not depend on any axioms -/
#guard_msgs in #print axioms leafLabel_witnessed
/-- info: 'KicsLean.witnessed_on_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms witnessed_on_path
/-- info: 'KicsLean.unknown_unresolved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unknown_unresolved
/-- info: 'KicsLean.unknown_empty_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unknown_empty_log

end KicsLean
