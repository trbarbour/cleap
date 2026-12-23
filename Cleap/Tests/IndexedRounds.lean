import Cleap.Tests.LocalDiscovery
import KicsLean.IndexedRounds
open Cleap.Std (N)

/-!
# Tests of indexed rounds and the run theorem (step U1)

doc/TASK-U1.md Z2, Z4, Z5, Z6; Z1 and Z3 are in `Cleap/Tests/RunTheorem.lean`.

* **Z6**: `sib` of step K2 (a shallow joint solution `x = 4` beside a branch that never ends) is
  witnessed through the run theorem (`sib_run`), and its stream holds the witness at every round
  from the run theorem's stage on (`sib_stream`).
* **Z2**: the same stages with a reference solver of **fixed** radius 3 and no closer: the leaf's
  leaf is never witnessed, at any credit (`z2_label`), so at no stage (`z2_unwitnessed`): every
  model this solver returns lies in `[-3, 3]` (`refSolverC_model_le`). The first ten rounds have
  the leaf unresolved while credit grows to 512 (`z2_stream`).
* **Z4**: two stages with equal fuel and different radius: the stream tells them apart by index
  (`z4_stream`).
* **Z5**: stopping on, on a finite query (`fin`, the atom alone): the run ends at its first
  exhaustive round, stage 5, whose candidate is witnessed (`z5_run`).
-/

namespace Cleap.Tests.IndexedRounds

set_option synthInstance.maxSize 1024

open KicsLean
open KicsLean.Linear
open Cleap.Tests.Branch
open Cleap.Tests.Prune (pview)
open Cleap.Tests.LocalDiscovery

/-- `sib` at every fuel: a refining program, trivially. -/
def sibR : Refining KicsLean.N.L := ⟨fun _ _ => sib, fun _ _ => N.L.Approx.refl sib⟩

/-- The stages of the reference schedule. -/
def refStage (j : Nat) : PStage := ⟨2 ^ j, 2 ^ j, 2 ^ j⟩

/-- What a stream shows: index, fuel, log length and the returned model. -/
def sview (r : IRounds KicsLean.N.L) : List (Nat × Nat × Nat × List Int) :=
  r.witnesses.map fun w => (w.1, w.2.1, w.2.2.answer.branch.log.length,
    match w.2.2.label with | .witnessed m => m | .unresolved => [])

/-! ## Z6: `sib` through the run theorem -/

theorem leaf_store_some : ∃ E, exactStore ctx6 leafB.map leafB.clog.cols = some E ∧
    checkModel (E.atoms ++ leafB.clog.toAtoms) [4] = true := by
  have hs := leaf_store
  cases hE : exactStore ctx6 leafB.map leafB.clog.cols with
  | none => rw [hE] at hs; cases hs
  | some E =>
    rw [hE] at hs
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
    exact ⟨E, rfl, hs.1⟩

/-- **Z6.** The run theorem on `sib`: from one stage on, every round of the reference schedule
witnesses the leaf. -/
theorem sib_run : ∃ σ J, ∀ j, J ≤ j → ∃ m, ⟨⟨.zero, leafB⟩, .witnessed m⟩ ∈
    (roundI ctx6 5 (refSchedule fun _ => none) sibR.run j).candidates ∧ leafB.Holds ctx6 σ := by
  obtain ⟨σ, hH⟩ := exists_holding
  obtain ⟨E, hE, hm⟩ := leaf_store_some
  exact ⟨σ, run_witnessed (β := Nat) ctx6 (fun _ => none) 5 sibR (n := 0)
    (fun _ _ => sib_branching) (sib_derivation hH) rfl hE (checkModel_sound hm)⟩

/-- **Z6, the stream** (N4). -/
theorem sib_stream : ∃ σ J, ∀ k j, J ≤ j → j ≤ k → ∃ m, (j, 2 ^ j, ⟨⟨.zero, leafB⟩, .witnessed m⟩) ∈
    (searchIStages ctx6 5 (refSchedule fun _ => none) false sibR.run (List.range (k + 1))
      IRounds.start).witnesses ∧ leafB.Holds ctx6 σ := by
  obtain ⟨σ, hH⟩ := exists_holding
  obtain ⟨E, hE, hm⟩ := leaf_store_some
  exact ⟨σ, run_stream (β := Nat) ctx6 (fun _ => none) 5 sibR (n := 0)
    (fun _ _ => sib_branching) (sib_derivation hH) rfl hE (checkModel_sound hm)⟩

/-- The stream of the first eight rounds: the witness from round 5 on, with the model `[4]`, tagged
with index and fuel; no round is exhaustive. -/
theorem sib_stream_8 :
    sview (searchIStages ctx6 5 (refSchedule fun _ => none) false sibR.run (List.range 8)
      IRounds.start) = [(5, 32, 1, [4]), (6, 64, 1, [4]), (7, 128, 1, [4])] ∧
    (searchIStages ctx6 5 (refSchedule fun _ => none) false sibR.run (List.range 8)
      IRounds.start).last.exhaustive = false := by
  decide +kernel

/-! ## Z2: the runner that forgets to change the solver -/

/-- The fixed-radius run: the reference stages, one solver of radius 3, no closer. -/
def fixed3 : ISchedule := ISchedule.const (refSolver 3) refStage

theorem leaf_store_eq : (exactStore ctx6 leafB.map leafB.clog.cols).map
    (fun E => E.atoms ++ leafB.clog.toAtoms) = some [.le ⟨[-1], 0⟩, .eq ⟨[2], -8⟩] := by
  decide +kernel

/-- Every model of the leaf's store gives its column `4`. -/
theorem leaf_models_four {ρ : Nat → Int} {Γ : List Atom}
    (hΓ : Γ = [.le ⟨[-1], 0⟩, .eq ⟨[2], -8⟩]) (h : Models ρ Γ) : ρ 0 = 4 := by
  subst hΓ
  have := h (.eq ⟨[2], -8⟩) (by simp)
  simp only [Atom.holds, Lin.eval, dot] at this
  omega

/-- **Z2, the label.** At radius 3 the leaf `2x = 8` is never witnessed, at any credit: every model
the solver returns lies in `[-3, 3]` (`refSolverC_model_le`), and every model of the store has
`x = 4`. -/
theorem z2_label (credit : Nat) (m : List Int) :
    leafLabel ctx6 (refSolver 3) credit leafB ≠ some (.witnessed m) := by
  intro hl
  have hs := leaf_store_eq
  cases hE : exactStore ctx6 leafB.map leafB.clog.cols with
  | none => rw [hE] at hs; cases hs
  | some E =>
    rw [hE] at hs
    simp only [Option.map_some, Option.some.injEq] at hs
    unfold leafLabel at hl
    rw [ite_eq_right (by decide), hE] at hl
    dsimp only at hl
    split at hl
    · cases hl
    · split at hl
      · rename_i m' hm
        cases hl
        obtain ⟨Δ, hΔ⟩ := findSome_modelOf _ hm
        have h4 := leaf_models_four hs (solve_model_sound _ _ _ _ Δ hΔ)
        have hle := refSolverC_model_le (fun _ => none) 3 credit _ hΔ
        simp only [envOf] at h4
        cases m' with
        | nil => simp at h4
        | cons x xs =>
          simp only [KicsLean.nthD_cons_zero] at h4
          have := hle x (List.mem_cons_self ..)
          omega
      · cases hl

/-- **Z2.** No round of the fixed-radius run has a witnessed candidate on the leaf. -/
theorem z2_unwitnessed (j : Nat) {c : Candidate KicsLean.N.L}
    (hc : c ∈ (roundI ctx6 5 fixed3 sibR.run j).candidates) (hb : c.answer.branch = leafB)
    (m : List Int) : c.label ≠ .witnessed m := by
  intro hw
  obtain ⟨k, -, hl⟩ := mem_searchP hc
  rw [hb, hw] at hl
  exact z2_label k m hl

/-- **Z2, the stream.** Ten rounds, credit up to `2 ^ 9`: no witness, never exhaustive. -/
theorem z2_stream :
    sview (searchIStages ctx6 5 fixed3 false sibR.run (List.range 10) IRounds.start) = [] ∧
    (searchIStages ctx6 5 fixed3 false sibR.run (List.range 10) IRounds.start).perRound.map
      (fun p => p.2.1.credit) = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] := by
  decide +kernel

/-! ## Z4: equal fuel, different radius -/

/-- Fuel, nodes and credit 64 at every index; the radius is the index. -/
def flat64 : ISchedule := ⟨fun _ => ⟨64, 64, 64⟩, fun j => refSolver j⟩

/-- **Z4.** Rounds 3, 5 and 6 have the same fuel: round 3 (radius 3) has no witness, rounds 5 and 6
(radius 5 and 6) have one each, and the stream tells them apart by index. -/
theorem z4_stream :
    sview (searchIStages ctx6 5 flat64 false sibR.run [3, 5, 6] IRounds.start) =
      [(5, 64, 1, [4]), (6, 64, 1, [4])] := by
  decide +kernel

/-- Forgetting the index loses the distinction: two entries with the same fuel and candidate. -/
theorem z4_forget :
    ((searchIStages ctx6 5 flat64 false sibR.run [3, 5, 6] IRounds.start).forget.witnesses.map
      (·.1)) = [64, 64] := by
  decide +kernel

/-! ## Z5: stopping on a finite query -/

/-- The atom alone: a finite query. -/
def fin : KicsLean.N.L := .guard g1 (.atom atom8) .zero

def finR : Refining KicsLean.N.L := ⟨fun _ _ => fin, fun _ _ => N.L.Approx.refl fin⟩

/-- **Z5.** With stopping on, the run over stages 0 to 9 ends at its first exhaustive round, 5: the
rounds before are not exhaustive (the leaf is unresolved below radius 4), and the last snapshot's
one candidate is witnessed. -/
theorem z5_run :
    let R := searchIStages ctx6 5 (refSchedule fun _ => none) true finR.run (List.range 10)
      IRounds.start
    R.perRound.map (·.1) = [0, 1, 2, 3, 4] ∧ R.last.exhaustive = true ∧
      pview R.last = ([(1, false, [4])], false, true, [], 2, 16, 2) ∧ sview R = [(4, 16, 1, [4])] := by
  decide +kernel

/-! ## N7: the returned model is a certificate; presence is not -/

/-- `x ≤ 1` (`x` is a number, so `x = 0` and `x = 1` both satisfy it) in front of a fixed result. -/
def two : KicsLean.N.L := .guard g1 (.atom ⟨[(Cleap.Tests.Constrained.xId, 1)], -1, .le⟩) .zero

theorem two_good : Completes.Good (β := Nat) two := .guard ⟨trivial, fun _ h => nomatch h⟩ .zero
theorem two_typed : TermTyping.Typed (β := Nat) ctx6 two := .guard trivial .zero

/-- The round: one candidate, its log one atom over the column `x`, witnessed by `[0]`; and `[1]`
is a model of the same store. -/
theorem two_round : (searchP ctx6 (refSolver 2) 100 5 two 10).candidates.map
    (fun c => (c.answer.branch.log.isEmpty, c.answer.branch.log.cols,
      match c.label with | .witnessed m => some m | .unresolved => none,
      (exactStore ctx6 c.answer.branch.map c.answer.branch.clog.cols).map
        (fun E => checkModel (E.atoms ++ c.answer.branch.clog.toAtoms) [1]))) =
    [(false, [Cleap.Tests.Constrained.xId], some [0], some true)] := by
  decide +kernel

/-- **N7.** The candidate's returned model `[0]` is a certificate for some valuation that holds for
its branch and gives its fixed result (N6). For that valuation the other model `[1]`, which also
satisfies the store, is rejected on the listed column `x`. The presence theorem alone
(`searchP_witnessed`) names no numbers, so it accepts either. -/
theorem two_certificate : ∃ c ∈ (searchP ctx6 (refSolver 2) 100 5 two 10).candidates,
    c.label = .witnessed [0] ∧
    (∃ (σ : Valuation) (v : Nat), c.answer.branch.Holds ctx6 σ ∧ Instance σ c.answer.value v ∧
      ModelCert σ c.answer.branch.log.cols [0] ∧ ¬ ModelCert σ c.answer.branch.log.cols [1]) ∧
    (∃ (σ : Valuation) (v : Nat), c.answer.branch.Holds ctx6 σ ∧ Instance σ c.answer.value v) := by
  have hr := two_round
  cases h : (searchP ctx6 (refSolver 2) 100 5 two 10).candidates with
  | nil => rw [h] at hr; cases hr
  | cons c cs =>
    have hm : c ∈ (searchP ctx6 (refSolver 2) 100 5 two 10).candidates := by
      rw [h]; exact List.mem_cons_self ..
    rw [h] at hr
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hr
    obtain ⟨⟨hne, hcols, hl, -⟩, -⟩ := hr
    cases hlab : c.label with
    | unresolved => rw [hlab] at hl; cases hl
    | witnessed m =>
      rw [hlab] at hl
      cases hl
      refine ⟨c, List.mem_cons_self .., hlab, ?_, searchP_witnessed (β := Nat) 10 two_good two_typed hm hlab⟩
      obtain ⟨σ, v, hH, hI, hC⟩ := searchP_witnessed_model (β := Nat) 10 two_good two_typed hm hlab hne
      refine ⟨σ, v, hH, hI, hC, fun hC' => ?_⟩
      have h0 := hC.2 0 (by rw [hcols]; decide)
      have h1 := hC'.2 0 (by rw [hcols]; decide)
      rw [h0] at h1
      simp [envOf] at h1

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.IndexedRounds.sib_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sib_run
/-- info: 'Cleap.Tests.IndexedRounds.sib_stream' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sib_stream
/-- info: 'Cleap.Tests.IndexedRounds.z2_unwitnessed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms z2_unwitnessed
/-- info: 'Cleap.Tests.IndexedRounds.two_certificate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_certificate

end Cleap.Tests.IndexedRounds
