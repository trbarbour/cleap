import Cleap.Tests.Fairness
import KicsLean.StoreBuilt
import KicsLean.Derive
import KicsLean.ScopedRepair

/-!
# The empty log (step S4, Q3: E12, K7)

doc/TASK-S4.md T11, E12, K7. `e12 = one ? (let x free; x + 1 = 3 &> x)`: a plain alternative beside
a constrained one. The plain leaf has an empty log, so the search labels it `witnessed []` without
the solver, the store or a model (`leafLabel`'s first case); `run_witnessed_empty` (T11) states the
run for it, and `run_witnessed_any` drops the log premise from the run theorem altogether.

* **E12** (`e12_plain`, `e12_constrained`): both answers covered by a run of the reference
  schedule. The plain one through T11, with its derivation by evaluation; the constrained one
  through E9 (`derivation_of_semA`) from its joint meaning under a valuation given by hand
  (`σC`, no search used to obtain it), then `run_witnessed_any`.
* **K7** (`k7`, the constrained alternative unsatisfiable: `x + 1 = 0`): the plain answer is still
  covered and witnessed at every round from some stage, whatever the closer (`k7_plain`); the
  table `k7_stages` (stages `0..5`, `pairCloser`) shows it from stage 1. The run is exhaustive from
  stage 2 in that table **only with a closer**: the box enumeration alone reports the empty interval
  as unknown and never closes it (K2 of A2), so with no closer the constrained leaf stays
  unresolved (`k7_stages_noCloser`, stages `0..7`). Both tables are only tables (G6 of
  doc/TASK-K3.md); `Cleap.Tests.K7Rounds` proves the claims for every stage: with the interval
  closer every round from stage 2 is exhaustive with the plain answer as its one candidate
  (`k7_interval_covered`), and with no closer no round is exhaustive (`k7_noCloser_never`).
-/

namespace Cleap.Tests.EmptyLog

set_option synthInstance.maxSize 1024

open Cleap.Tests
open KicsLean
open KicsLean.Linear

@[logic] def e12 : N := N.succ N.zero <|> (let x : N := free; atom!(x + 1 = 3) &> x)

/-- `DemandBound` for the lifted number type, by transport. -/
instance instDemandBound : DemandBound Cleap.Tests.N.L (β := Cleap.Tests.N) :=
  DemandBound.ofRef Cleap.Tests.N.L.toRef Cleap.Tests.N.L.ofRef (fun _ _ => rfl) id

def bview (ls : List Branch) : List (DecisionMap × AtomLog) := ls.map fun b => (b.map, b.log)

theorem mem_of_bview {ls : List Branch} {b : Branch} {p : DecisionMap × AtomLog}
    (h : p ∈ bview ls) (hp : p = (b.map, b.log)) : b ∈ ls := by
  simp only [bview, List.mem_map] at h
  obtain ⟨b', hb', he⟩ := h
  rw [hp] at he
  cases b; cases b'; simp only [Prod.mk.injEq] at he; rw [he.1, he.2] at hb'; exact hb'

/-! ## The plain answer, through T11 -/

/-- The plain leaf: the branch site `[2]` takes its first alternative; nothing logged. -/
def plainB : Branch := ⟨[(.prog [2], .ctor 0 0)], []⟩

theorem e12_root_kids : bview (bchildren e12.ctx Branch.root (BranchTerm.bprobe Branch.root
    (e12.L 0 Supply.root))) = [(plainB.map, plainB.log), ([(.prog [2], .ctor 1 0)], [])] := by
  decide +kernel

theorem e12_plain_isValue : (match BranchTerm.bprobe plainB (e12.L 0 Supply.root) with
    | .value _ => true | _ => false) = true := by
  decide +kernel

theorem e12_plain_value : ∃ a, BranchTerm.bprobe plainB (e12.L 0 Supply.root) = .value a := by
  have h := e12_plain_isValue
  revert h
  cases BranchTerm.bprobe plainB (e12.L 0 Supply.root) <;> simp

/-- Every root zero (the branch site takes its first alternative). -/
def σP : Valuation := Valuation.ofRoots fun _ => .app 0 []

theorem σP_holds : plainB.Holds e12.ctx σP where
  coherent := Valuation.ofRoots_coherent _
  wellTyped := wellTyped_ofRootsT fun p s h => by
    simp only [e12.ctx, e12.ctxR] at h
    repeat (first | (split at h) | cases h)
    all_goals first
      | (cases h; done)
      | (rename_i hr; have hp := congrArg List.reverse hr; rw [List.reverse_reverse] at hp; subst hp
         first | decide | (cases h; decide) | cases h)
  sat := (satB_iff _ _).1 (by decide)
  atoms := AtomLog.true_nil σP

theorem e12_plain_derivation {σ : Valuation} (hH : plainB.Holds e12.ctx σ) :
    ∃ a, JDerivation e12.ctx (e12.R.run 0 Supply.root) σ 1 plainB a := by
  obtain ⟨a, ha⟩ := e12_plain_value
  have hv0 := Branch.valid_root e12.ctx
  have hm : plainB ∈ bchildren e12.ctx Branch.root (BranchTerm.bprobe Branch.root (e12.L 0 Supply.root)) :=
    mem_of_bview (by rw [e12_root_kids]; exact List.mem_cons_self) rfl
  have hv := bchildren_valid (β := N) (e12.good 0) (e12.typed 0) hv0 plainB hm
  have h₀ : Branch.root.Holds e12.ctx σ :=
    { coherent := hH.coherent, wellTyped := hH.wellTyped, sat := (fun _ h => nomatch h),
      atoms := AtomLog.true_nil σ }
  exact ⟨a, .step hv0 h₀ hm (.nil hv hH), ha⟩

/-- **E12, the plain answer** (T11): from some stage, every round has the plain leaf witnessed by
the empty model, at any closer. -/
theorem e12_plain (closer : List Atom → Option Comb) : ∃ a J, ∀ j, J ≤ j →
    ⟨⟨a, plainB⟩, .witnessed []⟩ ∈
      (roundI e12.ctx 5 (refSchedule closer) e12.R.run j).candidates ∧ plainB.Holds e12.ctx σP := by
  obtain ⟨a, hD⟩ := e12_plain_derivation σP_holds
  exact ⟨a, run_witnessed_empty (β := N) e12.ctx closer 5 e12.R (n := 0)
    (fun m _ => e12.bbranching m) hD rfl⟩

/-! ## The constrained answer, through E9 -/

/-- The site `[2]` takes its second alternative, `x` (the root `[0]`) is `2`. -/
def σC : Valuation := Valuation.ofRoots fun p =>
  if p = [2] then .app 1 [] else if p = [0] then .app 1 [.app 1 [.app 0 []]] else .app 0 []

theorem σC_wellTyped : WellTypedValuation e12.ctx σC :=
  wellTyped_ofRootsT fun p s h => by
    simp only [e12.ctx, e12.ctxR] at h
    repeat (first | (split at h) | cases h)
    all_goals first
      | (cases h; done)
      | (rename_i hr; have hp := congrArg List.reverse hr; rw [List.reverse_reverse] at hp; subst hp
         first | decide | (cases h; decide) | cases h)

theorem e12_keysOK : KeysOK (KicsLean.N.L.guards (e12.L 0 Supply.root).toRef) = true := by
  decide +kernel

theorem e12_rootOK :
    (KicsLean.N.L.guards (e12.L 0 Supply.root).toRef).all (fun e => e.2.rootOK e12.ctx) = true := by
  decide +kernel

theorem e12_semC : BranchTerm.semA σC (e12.L 0 Supply.root) = .value (Cleap.Tests.N.L.ofVal 2) := by
  show (KicsLean.N.L.semA σC (e12.L 0 Supply.root).toRef).map _ = _
  have : KicsLean.N.L.semA σC (e12.L 0 Supply.root).toRef = .value 2 := by decide +kernel
  rw [this]; rfl

/-- **E12, the constrained answer**: from some stage, every round has a witnessed candidate that
holds under `σC` and has `2` as an instance. -/
theorem e12_constrained : ∃ J, ∀ j, J ≤ j →
    ∃ c ∈ (roundI e12.ctx 5 (refSchedule fun _ => none) e12.R.run j).candidates,
      (∃ m, c.label = .witnessed m) ∧ c.answer.branch.Holds e12.ctx σC ∧
        Instance σC c.answer.value (Cleap.Tests.N.L.ofVal 2) := by
  obtain ⟨d, b, v, hD, hI⟩ := derivation_of_semA (e12.good 0) (e12.typed 0)
    (KicsLean.N.L.keyCons_of_guards (σ := σC) e12_keysOK)
    (KicsLean.N.L.rootRefs_of_guards (σ := σC) e12_rootOK)
    (Valuation.ofRoots_coherent _) σC_wellTyped e12_semC
  obtain ⟨J, hJ⟩ := run_witnessed_any (β := N) e12.ctx (fun _ => none) 5 e12.R (n := 0)
    (fun m _ => e12.bbranching m) hD
  refine ⟨J, fun j hj => ?_⟩
  obtain ⟨m, hm, hH⟩ := hJ j hj
  exact ⟨_, hm, ⟨m, rfl⟩, hH, hI⟩

/-- E12's rounds: the plain answer witnessed by `[]` from stage 1; the constrained one by `[2]`
from stage 4; exhaustive from stage 4. -/
theorem e12_stages : (List.range 6).map (fun j =>
    let r := roundI e12.ctx 5 (refSchedule fun _ => none) e12.R.run j
    (r.exhaustive, r.candidates.map fun c =>
      (c.answer.branch.log.length, match c.label with | .witnessed m => some m | .unresolved => none))) =
    [(false, []), (false, [(0, some [])]), (false, [(0, some []), (1, none)]),
     (false, [(0, some []), (1, none)]), (true, [(0, some []), (1, some [2])]),
     (true, [(0, some []), (1, some [2])])] := by
  decide +kernel

/-! ## K7: the constrained alternative unsatisfiable -/

@[logic] def k7 : N := N.succ N.zero <|> (let x : N := free; atom!(x + 1 = 0) &> x)

/-- A closer that tries the combinations of two store atoms with multipliers `1` and `±1`. -/
def pairCloser (Γ : List Atom) : Option Comb :=
  ((List.range Γ.length).flatMap fun i => (List.range Γ.length).flatMap fun j =>
    [[(i, 1), (j, 1)], [(i, 1), (j, -1)]]).find? (checkClose Γ)

theorem k7_root_kids : bview (bchildren k7.ctx Branch.root (BranchTerm.bprobe Branch.root
    (k7.L 0 Supply.root))) = [(plainB.map, plainB.log), ([(.prog [2], .ctor 1 0)], [])] := by
  decide +kernel

theorem k7_plain_isValue : (match BranchTerm.bprobe plainB (k7.L 0 Supply.root) with
    | .value _ => true | _ => false) = true := by
  decide +kernel

theorem k7_plain_value : ∃ a, BranchTerm.bprobe plainB (k7.L 0 Supply.root) = .value a := by
  have h := k7_plain_isValue
  revert h
  cases BranchTerm.bprobe plainB (k7.L 0 Supply.root) <;> simp

theorem σP_holds7 : plainB.Holds k7.ctx σP where
  coherent := Valuation.ofRoots_coherent _
  wellTyped := wellTyped_ofRootsT fun p s h => by
    simp only [k7.ctx, k7.ctxR] at h
    repeat (first | (split at h) | cases h)
    all_goals first
      | (cases h; done)
      | (rename_i hr; have hp := congrArg List.reverse hr; rw [List.reverse_reverse] at hp; subst hp
         first | decide | (cases h; decide) | cases h)
  sat := (satB_iff _ _).1 (by decide)
  atoms := AtomLog.true_nil σP

/-- **K7, the plain answer** is covered and witnessed from some stage, whatever the closer. -/
theorem k7_plain (closer : List Atom → Option Comb) : ∃ a J, ∀ j, J ≤ j →
    ⟨⟨a, plainB⟩, .witnessed []⟩ ∈
      (roundI k7.ctx 5 (refSchedule closer) k7.R.run j).candidates ∧ plainB.Holds k7.ctx σP := by
  have hv0 := Branch.valid_root k7.ctx
  have hm : plainB ∈ bchildren k7.ctx Branch.root (BranchTerm.bprobe Branch.root (k7.L 0 Supply.root)) :=
    mem_of_bview (by rw [k7_root_kids]; exact List.mem_cons_self) rfl
  have hv := bchildren_valid (β := N) (k7.good 0) (k7.typed 0) hv0 plainB hm
  have h₀ : Branch.root.Holds k7.ctx σP :=
    { coherent := σP_holds7.coherent, wellTyped := σP_holds7.wellTyped,
      sat := (fun _ h => nomatch h), atoms := AtomLog.true_nil σP }
  obtain ⟨a, ha⟩ := k7_plain_value
  exact ⟨a, run_witnessed_empty (β := N) k7.ctx closer 5 k7.R (n := 0) (fun m _ => k7.bbranching m)
    (d := 1) ⟨.step hv0 h₀ hm (.nil hv σP_holds7), ha⟩ rfl⟩

/-- **K7, the rounds with a closer**, stages `0..5`: the plain answer witnessed from stage 1, the
unsatisfiable leaf closed, and every round listed exhaustive from stage 2. For every stage, with the
interval closer: `Cleap.Tests.K7Rounds.k7_interval_covered`. -/
theorem k7_stages : (List.range 6).map (fun j =>
    let r := roundI k7.ctx 5 (refSchedule pairCloser) k7.R.run j
    (r.exhaustive, r.candidates.map fun c =>
      (c.answer.branch.log.length, match c.label with | .witnessed m => some m | .unresolved => none))) =
    [(false, []), (false, [(0, some [])]), (true, [(0, some [])]), (true, [(0, some [])]),
     (true, [(0, some [])]), (true, [(0, some [])])] := by
  decide +kernel

/-- **K7 with no closer** (a finding), stages `0..7`: the box enumeration never closes the empty
interval, so the unsatisfiable leaf stays an unresolved candidate and no round listed is exhaustive.
For every stage: `Cleap.Tests.K7Rounds.k7_noCloser_never`. -/
theorem k7_stages_noCloser : (List.range 8).map (fun j =>
    let r := roundI k7.ctx 5 (refSchedule fun _ => none) k7.R.run j
    (r.exhaustive, r.candidates.map fun c =>
      (c.answer.branch.log.length, match c.label with | .witnessed m => some m | .unresolved => none))) =
    [(false, []), (false, [(0, some [])])] ++
      (List.range 6).map (fun _ => (false, [(0, some []), (1, none)])) := by
  decide +kernel

/-- **E13 on `e12`**: every stream entry carries one valuation that holds for the branch, gives
the instance, and certifies the returned model on the log's columns (the empty log with `[]`). -/
theorem e12_cert (k : Nat) {j n : Nat} {c : KicsLean.Candidate Cleap.Tests.N.L} {m : List Int}
    (h : (j, n, c) ∈ (KicsLean.searchIStages e12.ctx 5 (refSchedule fun _ => none) false e12.R.run
      (List.range k) KicsLean.IRounds.start).witnesses) (hl : c.label = .witnessed m) :
    ∃ (σ : Valuation) (v : Cleap.Tests.N), c.answer.branch.Holds e12.ctx σ ∧
      Instance σ c.answer.value v ∧ KicsLean.BranchTerm.semA σ (e12.R.run n KicsLean.Supply.root) = .value v ∧
      KicsLean.ModelCert σ c.answer.branch.log.cols m ∧ (c.answer.branch.log.isEmpty = true → m = []) :=
  KicsLean.searchIStages_cert e12.ctx 5 _ false e12.R.run e12.good e12.typed _ h hl

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.EmptyLog.e12_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms e12_plain
/-- info: 'Cleap.Tests.EmptyLog.e12_constrained' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms e12_constrained
/-- info: 'Cleap.Tests.EmptyLog.k7_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms k7_plain

end Cleap.Tests.EmptyLog
