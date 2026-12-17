import Cleap.Tests.Fairness
import KicsLean.IndexedRounds

/-!
# The run theorem on a generated query (step U1, Z7)

doc/TASK-U1.md Z7. `z7` is a `@[logic]` query: a recursive sibling that narrows a free number
forever (`never x`, from step F1) beside the shallow joint solution `2y = 8`, whose model `y = 4`
lies outside the first boxes.

What N3 (`run_witnessed`) asks, and where it comes from here:

| Hypothesis | Source |
| --- | --- |
| `Refining` | generated: `z7.R` |
| goodness at fuel 0 (for the derivation's validity) | generated: `z7.good` |
| typing at fuel 0 (likewise) | **by hand**: `z7_typed`. `cleap_typed` stops at the atom: its lemma list lacks `linAtom_typed` behind `Bool.L.ofRef`/`toRef` (REPORT-P1 F10) |
| `LawfulBProbe` of the lifted type (to carry the derivation) | **by hand**: `instLawfulBProbeN`, by transport through `N.L.toRef_mono`; the connection does not emit it |
| the joint derivation at fuel 0 | by evaluation (`decide +kernel`) and `bchildren_valid` |
| the exact store and a model | by evaluation |
| a branching bound common to every fuel | **not discharged**: a hypothesis of `z7_run`. Typing does not bound the arity of a branch site (`CtorOK` allows any arity-0 constructor there), so it needs a syntactic arity invariant of the generated code at every fuel |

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
    · exact Fairness.never.L.typed n _ _ (TermTyping.hole_typed (α := Cleap.Tests.N.L) rfl)
    · exact KicsLean.N.L.Typed.zero
  · intro x
    apply ensure.L_typed
    · show KicsLean.Bool.L.Typed _ (_root_.Bool.L.ofRef _).toRef
      simp only [_root_.Bool.L.toRef_ofRef]
      apply linAtom_typed
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact TermTyping.hole_typed (α := Cleap.Tests.N.L) rfl
    · exact KicsLean.N.L.Typed.zero

/-- **Monotone branch probes of the lifted type, by transport** (not emitted by the connection). -/
instance instLawfulBProbeN : LawfulBProbe Cleap.Tests.N.L := ⟨fun b {t t'} h => by
  rcases LawfulBProbe.bprobe_approx (α := KicsLean.N.L) (β := Nat) b (N.L.toRef_mono h) with hc | he
  · left; show (BranchTerm.bprobe b t.toRef).map _ = _; rw [hc]; rfl
  · right; show (BranchTerm.bprobe b t'.toRef).map _ = (BranchTerm.bprobe b t.toRef).map _; rw [he]⟩

/-! ## The derivation at fuel 0 -/

def midB : Branch := ⟨[(.prog [3], .ctor 1 0)], []⟩
def leafB : Branch := ⟨[(.prog [3], .ctor 1 0)], [(.prog [2], ⟨[(.prog [1], 2)], -8, .eq⟩)]⟩

def bview (ls : List Branch) : List (DecisionMap × AtomLog) := ls.map fun b => (b.map, b.log)

theorem root_kids : bview (bchildren z7.ctx Branch.root (BranchTerm.bprobe Branch.root
    (z7.L 0 Supply.root))) = [([(.prog [3], .ctor 0 0)], []), (midB.map, midB.log)] := by
  decide +kernel

theorem mid_kids : bview (bchildren z7.ctx midB (BranchTerm.bprobe midB (z7.L 0 Supply.root))) =
    [(leafB.map, leafB.log)] := by
  decide +kernel

theorem leaf_value : (match BranchTerm.bprobe leafB (z7.L 0 Supply.root) with
    | .value .zero => true | _ => false) = true := by
  decide +kernel

theorem z7_round : ((searchP z7.ctx (refSolver 4) 100 5 (z7.L 0 Supply.root) 10).candidates.map
    fun c => (c.answer.branch.map, c.answer.branch.log,
      match c.label with | .witnessed m => some m | .unresolved => none)) =
    [(leafB.map, leafB.log, some [4])] := by
  decide +kernel

theorem exists_holding : ∃ σ, leafB.Holds z7.ctx σ := by
  cases h : (searchP z7.ctx (refSolver 4) 100 5 (z7.L 0 Supply.root) 10).candidates with
  | nil => have := z7_round; rw [h] at this; cases this
  | cons c cs =>
    have hm : c ∈ (searchP z7.ctx (refSolver 4) 100 5 (z7.L 0 Supply.root) 10).candidates := by
      rw [h]; exact List.mem_cons_self ..
    have := z7_round
    rw [h] at this
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at this
    obtain ⟨⟨hmap, hlog, hl⟩, -⟩ := this
    have hb : c.answer.branch = leafB := by
      cases hc : c.answer.branch; rw [hc] at hmap hlog; simp only [leafB] at hmap hlog ⊢
      rw [hmap, hlog]
    cases hlab : c.label with
    | unresolved => rw [hlab] at hl; cases hl
    | witnessed m =>
      obtain ⟨σ, v, hH, -⟩ := searchP_witnessed (β := N) 10 (z7.good 0) (z7_typed 0) hm hlab
      exact ⟨σ, hb ▸ hH⟩

theorem mem_of_bview {ls : List Branch} {b : Branch} {p : DecisionMap × AtomLog}
    (h : p ∈ bview ls) (hp : p = (b.map, b.log)) : b ∈ ls := by
  simp only [bview, List.mem_map] at h
  obtain ⟨b', hb', he⟩ := h
  rw [hp] at he
  cases b; cases b'; simp only [Prod.mk.injEq] at he; rw [he.1, he.2] at hb'; exact hb'

theorem z7_derivation {σ : Valuation} (hH : leafB.Holds z7.ctx σ) :
    JDerivation z7.ctx (z7.R.run 0 Supply.root) σ 2 leafB N.L.zero := by
  have hv0 := Branch.valid_root z7.ctx
  have hm₁ : midB ∈ bchildren z7.ctx Branch.root (BranchTerm.bprobe Branch.root (z7.L 0 Supply.root)) :=
    mem_of_bview (by rw [root_kids]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)) rfl
  have hv₁ := bchildren_valid (β := N) (z7.good 0) (z7_typed 0) hv0 midB hm₁
  have hm₂ : leafB ∈ bchildren z7.ctx midB (BranchTerm.bprobe midB (z7.L 0 Supply.root)) :=
    mem_of_bview (by rw [mid_kids]; exact List.mem_singleton_self _) rfl
  have hv₂ := bchildren_valid (β := N) (z7.good 0) (z7_typed 0) hv₁ leafB hm₂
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

theorem leaf_store : ∃ E, exactStore z7.ctx leafB.map leafB.log.cols = some E ∧
    checkModel (E.atoms ++ leafB.log.toAtoms) [4] = true := by
  have hs : (exactStore z7.ctx leafB.map leafB.log.cols).map
      (fun E => checkModel (E.atoms ++ leafB.log.toAtoms) [4]) = some true := by decide +kernel
  cases hE : exactStore z7.ctx leafB.map leafB.log.cols with
  | none => rw [hE] at hs; cases hs
  | some E =>
    rw [hE] at hs
    simp only [Option.map_some, Option.some.injEq] at hs
    exact ⟨E, rfl, hs⟩

/-! ## Z7 -/

/-- **Z7.** N3 on the generated query, with every hypothesis discharged except the common branching
bound, which stays a hypothesis. -/
theorem z7_run (hA : ∀ m, BBranching z7.ctx (z7.R.run m Supply.root) 2) :
    ∃ σ J, ∀ j, J ≤ j → ∃ m, ⟨⟨N.L.zero, leafB⟩, .witnessed m⟩ ∈
      (roundI z7.ctx 5 (refSchedule fun _ => none) z7.R.run j).candidates ∧ leafB.Holds z7.ctx σ := by
  obtain ⟨σ, hH⟩ := exists_holding
  obtain ⟨E, hE, hm⟩ := leaf_store
  exact ⟨σ, run_witnessed (β := N) z7.ctx (fun _ => none) 5 z7.R (n := 0)
    (fun m _ => hA m) (z7_derivation hH) rfl hE (checkModel_sound hm)⟩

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
