import Cleap.Tests.SolverProgress
import KicsLean.Schedule

/-!
# Tests of local discovery (step K2, part A2, doc/TASK-K2.md H6)

**H6, an infinite sibling.** `sib` is a choice between a branch that never ends (a narrowing cut
at every fuel: the program is the same term at every fuel, so no round ever finishes that branch)
and a shallow joint solution, `2x = 8` with `x = 4`, two steps below the root.

* No round is exhaustive, at any credit, slice and node budget (`sib_never_exhaustive`, from
  `not_exhaustive_of_cutPath`), so coverage from an exhaustive last round
  (`searchPStages_complete`) says nothing here.
* Its solution is witnessed from an explicit stage on (`sib_witnessed`): at stage `j ≥ 8` with
  radius `j`, credit and nodes `2 ^ j` and slice 5, the round of the reference solver has a
  witnessed candidate on the leaf, which holds under the valuation of the derivation. The bound
  comes from H5 (`witnessed_of_derivation`): nodes `width 2 2 = 7`, credit
  `(refFuel j Γ + 2 · 5) · 2 ^ 2 = 16 j + 64`. The rounds witness it from stage 5 on
  (`sib_stages`).
-/

namespace Cleap.Tests.LocalDiscovery

set_option synthInstance.maxSize 1024

open KicsLean
open KicsLean.Linear
open Cleap.Tests.Branch
open Cleap.Tests.Prune (pview)
open Cleap.Tests.Constrained (xId)

/-- `2x = 8`. -/
def atom8 : LinAtom := ⟨[(xId, 2)], -8, .eq⟩

def sibAlts : Nat → KicsLean.N.L := fun k => if k = 0 then .cut else .guard g1 (.atom atom8) .zero

/-- A branch that never ends beside a shallow joint solution. -/
def sib : KicsLean.N.L := .choice c6 [0, 0] sibAlts

theorem sib_good : Completes.Good (β := Nat) sib := by
  refine KicsLean.N.L.Good.choice (Γ := []) trivial fun k a hk => ?_
  match k, hk with
  | 0, _ => exact .cut
  | 1, _ => exact .guard ⟨trivial, fun _ h => nomatch h⟩ .zero

theorem sib_typed : TermTyping.Typed (β := Nat) ctx6 sib := by
  refine KicsLean.N.L.Typed.choice (fun k a hk => ?_) fun k => ?_
  · match k, hk with
    | 0, h => cases h; exact ⟨rfl, rfl⟩
    | 1, h => cases h; exact ⟨rfl, rfl⟩
  · by_cases hk : k = 0
    · simp only [sibAlts, hk, ite_true]; exact .cut
    · simp only [sibAlts, hk, ite_false]; exact .guard trivial .zero

/-! ## No exhaustive round -/

def cutB : Branch := ⟨[(c6, .ctor 0 0)], []⟩
def midB : Branch := ⟨[(c6, .ctor 1 0)], []⟩
def leafB : Branch := ⟨[(c6, .ctor 1 0)], [(g1, atom8)]⟩

theorem root_kids : bchildren ctx6 Branch.root (KicsLean.N.L.bprobe Branch.root sib) = [cutB, midB] := rfl

theorem mid_kids : (bchildren ctx6 midB (KicsLean.N.L.bprobe midB sib)).map (fun b => (b.map, b.log)) =
    [(leafB.map, leafB.log)] := by
  decide +kernel

theorem mem_of_view {ls : List Branch} {b : Branch} (h : ls.map (fun b => (b.map, b.log)) = [(b.map, b.log)]) :
    b ∈ ls := by
  match ls, h with
  | [b'], h =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at h
    cases b'; cases b; simp only at h; rw [h.1, h.2]; exact List.mem_cons_self ..
  | [], h => exact nomatch h
  | _ :: _ :: _, h => simp at h

theorem leaf_value : (match KicsLean.N.L.bprobe leafB sib with | .value v => v.toNat? | _ => none) = some 0 := by
  decide +kernel

theorem leaf_probe : KicsLean.N.L.bprobe leafB sib = .value .zero := by
  have h := leaf_value
  split at h
  · rename_i v hv
    rw [hv]
    cases v with
    | zero => rfl
    | succ n =>
      simp only [KicsLean.N.L.toNat?] at h
      obtain ⟨k, -, hk⟩ := Option.map_eq_some_iff.mp h
      exact absurd hk (Nat.succ_ne_zero k)
    | _ => cases h
  · cases h

theorem sib_cutPath : CutPath ctx6 sib Branch.root :=
  .step (b₁ := cutB) (show cutB ∈ bchildren ctx6 Branch.root (KicsLean.N.L.bprobe Branch.root sib) by
    rw [root_kids]; exact List.mem_cons_self ..) rfl (.here (show KicsLean.N.L.bprobe cutB sib = .cut by decide +kernel))

/-- **H6, first half.** -/
theorem sib_never_exhaustive (solver : List Atom → Verdict) (credit slice budget : Nat) :
    (searchP ctx6 solver credit slice sib budget).exhaustive = false :=
  not_exhaustive_of_cutPath ctx6 sib sib_cutPath solver credit slice budget

/-! ## Bounded branching -/

theorem sib_branching : BBranching ctx6 sib 2 := by
  intro b
  show (bchildren ctx6 b (KicsLean.N.L.bprobe b sib)).length ≤ 2
  simp only [sib, KicsLean.N.L.bprobe]
  split
  · simp [bchildren, branchMaps]
  · split
    · rename_i k _
      by_cases hk : k = 0
      · simp [sibAlts, hk, bchildren, KicsLean.N.L.bprobe]
      · simp only [sibAlts, hk, ite_false, KicsLean.N.L.bprobe]
        split
        · simp only [bchildren]; split <;> simp
        · split <;> simp [bchildren]
    · simp [bchildren]

/-! ## The joint derivation -/

/-- A round that witnesses the leaf, from which a valuation holding on it is read. -/
theorem sib_round : (searchP ctx6 (refSolver 4) 100 5 sib 10).candidates.map
    (fun c => (c.answer.branch.map, c.answer.branch.log,
      match c.label with | .witnessed m => some m | .unresolved => none)) =
    [(leafB.map, leafB.log, some [4])] := by
  decide +kernel

theorem exists_holding : ∃ σ, leafB.Holds ctx6 σ := by
  cases h : (searchP ctx6 (refSolver 4) 100 5 sib 10).candidates with
  | nil => have := sib_round; rw [h] at this; cases this
  | cons c cs =>
    have hm : c ∈ (searchP ctx6 (refSolver 4) 100 5 sib 10).candidates := by
      rw [h]; exact List.mem_cons_self ..
    have := sib_round
    rw [h] at this
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at this
    obtain ⟨⟨hmap, hlog, hl⟩, -⟩ := this
    have hb : c.answer.branch = leafB := by
      cases hc : c.answer.branch; rw [hc] at hmap hlog; simp only [leafB] at hmap hlog ⊢
      rw [hmap, hlog]
    cases hlab : c.label with
    | unresolved => rw [hlab] at hl; cases hl
    | witnessed m =>
      obtain ⟨σ, v, hH, -⟩ := searchP_witnessed (β := Nat) 10 sib_good sib_typed hm hlab
      exact ⟨σ, hb ▸ hH⟩

theorem sib_derivation {σ : Valuation} (hH : leafB.Holds ctx6 σ) :
    JDerivation ctx6 sib σ 2 leafB .zero := by
  have hv0 := Branch.valid_root ctx6
  have hm₁ : midB ∈ bchildren ctx6 Branch.root (BranchProbe.bprobe Branch.root sib) := by
    show midB ∈ bchildren ctx6 Branch.root (KicsLean.N.L.bprobe Branch.root sib)
    rw [root_kids]; simp
  have hv₁ := bchildren_valid (β := Nat) sib_good sib_typed hv0 midB hm₁
  have hm₂ : leafB ∈ bchildren ctx6 midB (BranchProbe.bprobe midB sib) := by
    exact mem_of_view mid_kids
  have hv₂ := bchildren_valid (β := Nat) sib_good sib_typed hv₁ leafB hm₂
  have h₀ : Branch.root.Holds ctx6 σ :=
    { coherent := hH.coherent, wellTyped := hH.wellTyped, sat := (fun _ h => nomatch h),
      atoms := AtomLog.true_nil σ }
  have h₁ : midB.Holds ctx6 σ :=
    { coherent := hH.coherent, wellTyped := hH.wellTyped, sat := hH.sat, atoms := AtomLog.true_nil σ }
  exact ⟨.step hv0 h₀ hm₁ (.step hv₁ h₁ hm₂ (.nil hv₂ hH)),
    leaf_probe⟩

/-! ## Witnessed from an explicit stage -/

theorem leaf_store : (exactStore ctx6 leafB.map leafB.clog.cols).map
    (fun E => (checkModel (E.atoms ++ leafB.clog.toAtoms) [4],
      storeWidth (E.atoms ++ leafB.clog.toAtoms))) = some (true, 1) := by
  decide +kernel

theorem pow_bound : ∀ j, 8 ≤ j → 16 * j + 64 ≤ 2 ^ j
  | 8, _ => by decide
  | j + 9, _ => by
    have := pow_bound (j + 8) (by omega)
    rw [Nat.pow_succ]; omega

/-- **H6, second half.** From stage 8 on, with radius, credit and nodes taken from the stage, the
round of the reference solver witnesses the leaf, which holds under the derivation's valuation. -/
theorem sib_witnessed : ∃ σ, ∀ j, 8 ≤ j →
    ∃ m, ⟨⟨.zero, leafB⟩, .witnessed m⟩ ∈ (searchP ctx6 (refSolver j) (2 ^ j) 5 sib (2 ^ j)).candidates ∧
      leafB.Holds ctx6 σ := by
  obtain ⟨σ, hH⟩ := exists_holding
  refine ⟨σ, fun j hj => ?_⟩
  have hs := leaf_store
  cases hE : exactStore ctx6 leafB.map leafB.clog.cols with
  | none => rw [hE] at hs; cases hs
  | some E =>
    rw [hE] at hs
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨hcm, hw⟩ := hs
    have hp := pow_bound j hj
    have h7 : 7 ≤ 2 ^ j := by omega
    refine witnessed_of_derivation (β := Nat) ctx6 (fun _ => none) 5 sib_branching (sib_derivation hH)
      rfl hE (checkModel_sound hcm) (r := j) (fun i hi => ?_) (by simp [width]; omega) ?_
    · rw [hw] at hi
      have : i = 0 := by omega
      subst this; simp [envOf]; omega
    · simp only [refFuel, hw, Nat.pow_one]; omega

/-- **W1 on `sib`** (after K2): the general schedule theorem gives the same shape with an
unnamed stage; `sib_witnessed` names it (8), and `sib_stages` shows the first (5). -/
theorem sib_schedule : ∃ σ J, ∀ j, J ≤ j →
    ∃ m, ⟨⟨.zero, leafB⟩, .witnessed m⟩ ∈ (searchP ctx6 (refSolver j) (2 ^ j) 5 sib (2 ^ j)).candidates ∧
      leafB.Holds ctx6 σ := by
  obtain ⟨σ, hH⟩ := exists_holding
  have hs := leaf_store
  cases hE : exactStore ctx6 leafB.map leafB.clog.cols with
  | none => rw [hE] at hs; cases hs
  | some E =>
    rw [hE] at hs
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
    exact ⟨σ, schedule_witnessed (β := Nat) ctx6 (fun _ => none) 5 sib_branching (sib_derivation hH)
      rfl hE (checkModel_sound hs.1)⟩

/-- The rounds by stage: nothing up to stage 1, unresolved at stages 2 to 4, witnessed from 5 on,
never exhaustive. -/
theorem sib_stages : (List.range 10).map (fun j => pview (searchP ctx6 (refSolver j) (2 ^ j) 5 sib (2 ^ j))) =
    [([], false, false, [], 1, 0, 0), ([], false, false, [], 2, 0, 0),
     ([(1, true, [])], true, false, [], 4, 2, 2), ([(1, true, [])], true, false, [], 4, 4, 2),
     ([(1, true, [])], true, false, [], 4, 8, 2), ([(1, false, [4])], false, false, [], 4, 16, 2),
     ([(1, false, [4])], false, false, [], 4, 32, 2), ([(1, false, [4])], false, false, [], 4, 64, 2),
     ([(1, false, [4])], false, false, [], 4, 128, 2), ([(1, false, [4])], false, false, [], 4, 256, 2)] := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.LocalDiscovery.sib_witnessed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sib_witnessed
/-- info: 'Cleap.Tests.LocalDiscovery.sib_schedule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sib_schedule

end Cleap.Tests.LocalDiscovery
