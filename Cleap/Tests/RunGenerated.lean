import Cleap.Tests.Fairness
import KicsLean.IndexedRounds
import KicsLean.StoreBuilt
import KicsLean.ScopedRepair
open Cleap.Std (N)

/-!
# The run theorem on a generated query (step U1, Z7)

doc/TASK-U1.md Z7. `z7` is a `@[logic]` query: a recursive sibling that narrows a free number
forever (`never x`, from step F1) beside the shallow joint solution `2y = 8`, whose model `y = 4`
lies outside the first boxes.

What N3 (`run_witnessed`) asks, and where it comes from here (step S4 discharged the rest):

| Hypothesis | Source |
| --- | --- |
| `Refining` | generated: `z7.R` |
| goodness at fuel 0 (for the derivation's validity) | generated: `z7.good` |
| typing at fuel 0 (likewise) | generated: `z7.typed` (S4 A4: `linAtom_typed'` behind the lifted wrapper). `z7_typed` stays as the hand-proved fixture |
| `LawfulBProbe` of the lifted type (to carry the derivation) | generated: `N.L.instLawfulBProbe`, by transport (S4 A4) |
| the joint derivation at fuel 0 | by evaluation (`decide +kernel`) and `bchildren_valid` |
| a holding valuation | by hand: `σ7` (no search is used to obtain it; `exists_holding` is gone) |
| the exact store and a model | by evaluation (`z7_run`), or from the derivation (`z7_run_valid`, S4 E1–E4) |
| a branching bound common to every fuel | generated: `z7.bbranching`, from the bound on alternatives `z7.alts` (S4 A3, E5) |

The rounds (`z7_stages`): never exhaustive, the nodes grow with the stage, the witness `[4]` from
stage 5 on.
-/

namespace Cleap.Tests.RunGenerated

set_option synthInstance.maxSize 1024

open Cleap.Tests
open KicsLean
open KicsLean.Linear

/-- A recursive sibling beside a shallow joint solution. -/
@[logic] def z7 : N :=
  (let x : N := free; Fairness.never x &> N.zero) <|> (let y : N := free; atom!(2 * y = 8) &> N.zero)

/-- **Typing, by hand**: the walker's steps, plus `linAtom_typed` behind `ofRef`/`toRef`. -/
theorem z7_typed : ∀ n, TermTyping.Typed z7.ctx (z7.L n Supply.root) := fun n => by
  unfold z7.L
  apply Cleap.choice2_typed
  · exact choiceOK_branch rfl
  · intro x
    apply ensure.L_typed
    · exact Fairness.never.L.typed n _ _ (TermTyping.hole_typed (α := Cleap.Std.N.L) rfl)
    · exact KicsLean.N.L.Typed.zero
  · intro x
    apply ensure.L_typed
    · show KicsLean.Bool.L.Typed _ (_root_.Bool.L.ofRef _).toRef
      simp only [_root_.Bool.L.toRef_ofRef]
      apply linAtom_typed
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact TermTyping.hole_typed (α := Cleap.Std.N.L) rfl
    · exact KicsLean.N.L.Typed.zero

/-- **E7.** The generator now types `z7` (`z7.typed`, through `linAtom_typed'` behind the lifted
wrapper) and emits `LawfulBProbe` for the lifted type (`N.L.instLawfulBProbe`, by transport);
`z7_typed` above stays as the one hand-proved typing fixture. -/
example : ∀ n, TermTyping.Typed z7.ctx (z7.L n Supply.root) := z7.typed
example : LawfulBProbe Cleap.Std.N.L := N.L.instLawfulBProbe

/-! ## The derivation at fuel 0 -/

def midB : Branch := ⟨[(.prog [3], .ctor 1 0)], []⟩
def leafB : Branch := ⟨[(.prog [3], .ctor 1 0)], [(.prog [2], ⟨[(.prog [1], 2)], -8, .eq⟩)]⟩

def bview (ls : List Branch) : List (DecisionMap × AtomLog) := ls.map fun b => (b.map, b.log)

theorem root_kids : bview (bchildren z7.ctx Branch.root (BranchProbe.bprobe Branch.root
    (z7.L 0 Supply.root))) = [([(.prog [3], .ctor 0 0)], []), (midB.map, midB.log)] := by
  decide +kernel

theorem mid_kids : bview (bchildren z7.ctx midB (BranchProbe.bprobe midB (z7.L 0 Supply.root))) =
    [(leafB.map, leafB.log)] := by
  decide +kernel

theorem leaf_value : (match BranchProbe.bprobe leafB (z7.L 0 Supply.root) with
    | .value .zero => true | _ => false) = true := by
  decide +kernel

theorem z7_round : ((searchP z7.ctx (refSolver 4) 100 5 (z7.L 0 Supply.root) 10).candidates.map
    fun c => (c.answer.branch.map, c.answer.branch.log,
      match c.label with | .witnessed m => some m | .unresolved => none)) =
    [(leafB.map, leafB.log, some [4])] := by
  decide +kernel

/-- **The witness's valuation, by hand** (T9: no fact of a search is used to obtain it): the
branch site `[3]` takes its second alternative, `y` (the root `[1]`) is `4`, every other root
`0`. -/
def σ7 : Valuation := Valuation.ofRoots fun p =>
  if p = [1] then .app 1 [.app 1 [.app 1 [.app 1 [.app 0 []]]]]
  else if p = [3] then .app 1 []
  else .app 0 []

theorem σ7_wellTyped : WellTypedValuation z7.ctx σ7 :=
  wellTyped_ofRootsT fun p s h => by
    simp only [z7.ctx, z7.ctxR] at h
    repeat (first | (split at h) | cases h)
    all_goals first
      | (cases h; done)
      | (rename_i hr; have hp := congrArg List.reverse hr; rw [List.reverse_reverse] at hp; subst hp
         first | decide | (cases h; decide) | cases h)

theorem σ7_holds : leafB.Holds z7.ctx σ7 where
  coherent := Valuation.ofRoots_coherent _
  wellTyped := σ7_wellTyped
  sat := (satB_iff _ _).1 (by decide)
  atoms := fun e he => by
    simp only [leafB, List.mem_singleton] at he
    subst he; decide

theorem mem_of_bview {ls : List Branch} {b : Branch} {p : DecisionMap × AtomLog}
    (h : p ∈ bview ls) (hp : p = (b.map, b.log)) : b ∈ ls := by
  simp only [bview, List.mem_map] at h
  obtain ⟨b', hb', he⟩ := h
  rw [hp] at he
  cases b; cases b'; simp only [Prod.mk.injEq] at he; rw [he.1, he.2] at hb'; exact hb'

theorem z7_derivation {σ : Valuation} (hH : leafB.Holds z7.ctx σ) :
    JDerivation z7.ctx (z7.R.run 0 Supply.root) σ 2 leafB N.L.zero := by
  have hv0 := Branch.valid_root z7.ctx
  have hm₁ : midB ∈ bchildren z7.ctx Branch.root (BranchProbe.bprobe Branch.root (z7.L 0 Supply.root)) :=
    mem_of_bview (by rw [root_kids]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)) rfl
  have hv₁ := bchildren_valid (β := N) (z7.good 0) (z7.typed 0) hv0 midB hm₁
  have hm₂ : leafB ∈ bchildren z7.ctx midB (BranchProbe.bprobe midB (z7.L 0 Supply.root)) :=
    mem_of_bview (by rw [mid_kids]; exact List.mem_singleton_self _) rfl
  have hv₂ := bchildren_valid (β := N) (z7.good 0) (z7.typed 0) hv₁ leafB hm₂
  have h₀ : Branch.root.Holds z7.ctx σ :=
    { coherent := hH.coherent, wellTyped := hH.wellTyped, sat := (fun _ h => nomatch h),
      atoms := AtomLog.true_nil σ }
  have h₁ : midB.Holds z7.ctx σ :=
    { coherent := hH.coherent, wellTyped := hH.wellTyped, sat := hH.sat, atoms := AtomLog.true_nil σ }
  refine ⟨.step hv0 h₀ hm₁ (.step hv₁ h₁ hm₂ (.nil hv₂ hH)), ?_⟩
  have := leaf_value
  split at this
  · assumption
  · cases this

theorem leaf_store : ∃ E, exactStore z7.ctx leafB.map leafB.clog.cols = some E ∧
    checkModel (E.atoms ++ leafB.clog.toAtoms) [4] = true := by
  have hs : (exactStore z7.ctx leafB.map leafB.clog.cols).map
      (fun E => checkModel (E.atoms ++ leafB.clog.toAtoms) [4]) = some true := by decide +kernel
  cases hE : exactStore z7.ctx leafB.map leafB.clog.cols with
  | none => rw [hE] at hs; cases hs
  | some E =>
    rw [hE] at hs
    simp only [Option.map_some, Option.some.injEq] at hs
    exact ⟨E, rfl, hs⟩

/-! ## Z7 -/

/-- **Z7, E6.** N3 on the generated query, every hypothesis discharged: the common branching bound
is generated (`z7.bbranching`, step S4 A3), the valuation given by hand (`σ7`). -/
theorem z7_run :
    ∃ σ J, ∀ j, J ≤ j → ∃ m, ⟨⟨N.L.zero, leafB⟩, .witnessed m⟩ ∈
      (roundI z7.ctx 5 (refSchedule fun _ => none) z7.R.run j).candidates ∧ leafB.Holds z7.ctx σ := by
  obtain ⟨E, hE, hm⟩ := leaf_store
  exact ⟨σ7, run_witnessed (β := N) z7.ctx (fun _ => none) 5 z7.R (n := 0)
    (fun m _ => z7.bbranching m) (z7_derivation σ7_holds) rfl hE (checkModel_sound hm)⟩

/-- **E6 with S4's corollaries**: no model and no store premise either (`run_witnessed_valid`):
the store and the model come from the derivation (E1, E3). -/
theorem z7_run_valid :
    ∃ J, ∀ j, J ≤ j → ∃ m, ⟨⟨N.L.zero, leafB⟩, .witnessed m⟩ ∈
      (roundI z7.ctx 5 (refSchedule fun _ => none) z7.R.run j).candidates ∧
        leafB.Holds z7.ctx σ7 :=
  run_witnessed_valid (β := N) z7.ctx (fun _ => none) 5 z7.R (n := 0)
    (fun m _ => z7.bbranching m) (z7_derivation σ7_holds) rfl

/-- **Z7, the rounds** of the reference schedule, stages 0 to 7. -/
theorem z7_stages : (List.range 8).map (fun j =>
    let r := roundI z7.ctx 5 (refSchedule fun _ => none) z7.R.run j
    (r.exhaustive, r.nodes, r.candidates.map fun c =>
      match c.label with | .witnessed m => some m | .unresolved => none)) =
    [(false, 1, []), (false, 2, []), (false, 4, []), (false, 8, [none]), (false, 16, [none]),
     (false, 32, [some [4]]), (false, 64, [some [4]]), (false, 128, [some [4]])] := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.RunGenerated.z7_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms z7_run
/-- info: 'Cleap.Tests.RunGenerated.z7_typed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms z7_typed

end Cleap.Tests.RunGenerated
