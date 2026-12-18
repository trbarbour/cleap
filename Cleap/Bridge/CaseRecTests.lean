import Cleap.Bridge.CaseRec
import Cleap.Bridge.PairGenTests

/-!
# Cleap.Bridge.CaseRecTests: cases whose branches recur, paired by hand (step V6.2, V6.3)

doc/TASK-V6.md. Each proof below is a hand application of the rules of `Cleap.Bridge.CaseRec`
(L1, L6) and of the rules the generator already uses; the generator is not changed (V6.4 waits
for step V5).

* **L3, `caseRec`** (`Cleap.Bridge.PairGenTests.caseRec`, which `#logic_pairing` refuses, M1):
  `let x := free; match x with | 0 => 0 | p + 1 => p + p`, complete by `CmpF.caseF` and sound by
  `Snd.case`; then the pairing and coverage by `covered_of_cmpF`, every other argument generated.
* **L4, `caseFail`**: the zero branch fails and the successor branch recurs. Paired, and every
  joint answer is read from the successor branch (`caseFail_obs_succ`); the failing branch owes
  nothing (W2).
* **M2, `caseNestRec`**: a case on the predecessor nested in a recursive branch, in the
  recursion's scrutinee: `CmpF.caseF` outside, `Cmp.caseC` for the inner case.
* **L5, the hazard** (`caseHaz_hazard`): a recursive scrutinee `x + x` whose predecessor at fuel 1
  is strictly below the one at fuel 2, and a branch that demands it.
* **L6, `caseHaz`**: `let x := free; match x + x with | 0 => 0 | p + 1 => p`, complete by
  `CmpF.caseRec` at the generator's one-fuel prediction, and paired.
-/

namespace Cleap.Bridge.CaseRecTests

open Cleap.Source (Tm Val Obs Le)
open KicsLean (Valuation Coherent)
open KicsLean.N.L (Approx)
open Cleap.Tests (N)
open Cleap.Tests.AtomSurface (val gn)
open PVal PairSound PairComplete PairCompleteF PairRec PairRecGen PairLetF PairGenRules CaseRec
open Cleap.Bridge.AtomPairedGen (s₀ hl IsCaseL IsCaseG)
open Cleap.Bridge.LetFuelCall (addV_cmpF addV_snd)
open Cleap.Bridge.PairRoute (suppEnv_get)
open Cleap.Bridge.PairGenTests

/-! ## L3: `caseRec` -/

theorem caseRec_reads : source% caseRec =
    .let_ .free (.caseNat (.var .here) .nzero (Tm.add (.var .here) (.var .here))) := rfl

theorem caseRec_toRef (n : Nat) :
    (caseRec.L n s₀).toRef = caseL n .zero (fun p => addR n p p) (hl 0) := by
  have hL : IsCaseL caseRec.M1.L caseRec.M1.G := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hG : IsCaseG caseRec.M1.G := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  simp only [caseRec.L, hL.toRef hG, add_toRef, N.L.toRef_ofRef]
  rfl

/-- **L3, completeness**: `CmpF.caseF` with the scrutinee at one target (the root hole) and the
successor branch over the family `j ↦ addR j p p`. -/
theorem caseRec_cmpF : CmpF caseRec.ctx [] .nil (source% caseRec)
    fun n => (caseRec.L n KicsLean.Supply.root).toRef :=
  CmpF.of_eq (T' := fun n => caseL n .zero (fun p => addR n p p) (hl 0)) caseRec_toRef
    (CmpF.letC [[0]] (Cmp.toF (n := 0) (Cmp.free (p := [0]) rfl (by decide)))
      (fun _ => .hole (by decide))
      (CmpF.caseF (TZ := fun _ => .zero) (TF := fun j p => addR j p p) []
        (Cmp.var .here) (fun h => suppEnv_get h .here)
        (Cmp.toF (n := 0) Cmp.nzero) (fun _ => Approx.refl _)
        (fun _ => addV_cmpF .here .here) (fun p => addR_refines p p)))

/-- **L3, soundness**: `Snd.case` at each fuel. -/
theorem caseRec_snd (n : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil (source% caseRec) (caseRec.L n s₀).toRef := by
  rw [caseRec_toRef]
  exact Snd.let_ (t₁ := hl 0) Snd.free
    (Snd.case hσ (Snd.var rfl) Snd.nzero fun _ => addV_snd hσ n rfl rfl)

/-- **L3, the pairing.** -/
theorem caseRec_paired : AtomPaired.SourceLevelA caseRec.ctx (source% caseRec) AtomPaired.encNat
    fun n s => (caseRec.L n s).toRef :=
  paired_ofF (fun n σ hσ => caseRec_snd n σ hσ) caseRec_cmpF
    (by natOnly_tac caseRec.ctx caseRec.ctxR)

/-- **L3, coverage**: one application of `covered_of_cmpF`, every other argument generated. -/
theorem caseRec_covered : Cleap.Bridge.Covered caseRec.ctx Cleap.Bridge.defaultSchedule
    (source% caseRec) Cleap.Bridge.scalarView caseRec.R.run :=
  Cleap.Bridge.PairRoute.covered_of_cmpF caseRec.R caseRec_cmpF
    (by natOnly_tac caseRec.ctx caseRec.ctxR) caseRec.good caseRec.typed caseRec.keyCons
    caseRec.legal caseRec.bbranching

/-! ## L4: a failing zero branch, a recursive successor branch -/

/-- The zero branch fails; the successor branch recurs. -/
@[logic] def caseFail : N :=
  let x : N := free
  match x with
  | .zero => failed
  | .succ p => Cleap.Tests.Constraints.add p p

theorem caseFail_reads : source% caseFail =
    .let_ .free (.caseNat (.var .here) .failed (Tm.add (.var .here) (.var .here))) := rfl

theorem caseFail_toRef (n : Nat) :
    (caseFail.L n s₀).toRef = caseL n .fail (fun p => addR n p p) (hl 0) := by
  have hL : IsCaseL caseFail.M1.L caseFail.M1.G := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hG : IsCaseG caseFail.M1.G := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  simp only [caseFail.L, hL.toRef hG, add_toRef, N.L.toRef_ofRef]
  rfl

/-- **L4, completeness.** The failing branch is paired with `Cmp.failed` at any target; it is
never asked for fuel. -/
theorem caseFail_cmpF : CmpF caseFail.ctx [] .nil (source% caseFail)
    fun n => (caseFail.L n KicsLean.Supply.root).toRef :=
  CmpF.of_eq (T' := fun n => caseL n .fail (fun p => addR n p p) (hl 0)) caseFail_toRef
    (CmpF.letC [[0]] (Cmp.toF (n := 0) (Cmp.free (p := [0]) rfl (by decide)))
      (fun _ => .hole (by decide))
      (CmpF.caseF (TZ := fun _ => .fail) (TF := fun j p => addR j p p) []
        (Cmp.var .here) (fun h => suppEnv_get h .here)
        (Cmp.toF (n := 0) Cmp.failed) (fun _ => Approx.refl _)
        (fun _ => addV_cmpF .here .here) (fun p => addR_refines p p)))

theorem caseFail_snd (n : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil (source% caseFail) (caseFail.L n s₀).toRef := by
  rw [caseFail_toRef]
  exact Snd.let_ (t₁ := hl 0) Snd.free
    (Snd.case hσ (Snd.var rfl) Snd.failed fun _ => addV_snd hσ n rfl rfl)

/-- **L4, the pairing.** -/
theorem caseFail_paired : AtomPaired.SourceLevelA caseFail.ctx (source% caseFail)
    AtomPaired.encNat fun n s => (caseFail.L n s).toRef :=
  paired_ofF (fun n σ hσ => caseFail_snd n σ hσ) caseFail_cmpF
    (by natOnly_tac caseFail.ctx caseFail.ctxR)

/-- **L4, every observation comes from the successor branch**: a joint answer `b` is read at a
fuel and assignment under which the unknown is the successor of some predecessor `p`, and `b` is
the value of the successor branch over `p`. -/
theorem caseFail_obs_succ {b : Nat}
    (h : KicsLean.answersA caseFail.ctx (fun n s => (caseFail.L n s).toRef) b) :
    ∃ n σ p, Coherent σ ∧ pval σ (hl 0) = .succ (pval σ p) ∧
      pval σ (addR n p p) = Val.ofNat b := by
  obtain ⟨n, σ, hσ, -, hb⟩ := h
  have hb' : pval σ (caseL n .fail (fun p => addR n p p) (hl 0)) = Val.ofNat b := by
    rw [← caseFail_toRef]; exact (pval_iff σ _ b).mp hb
  rcases pval_caseL hσ .fail (fun p => addR n p p) (hl 0) n with e | ⟨-, e⟩ | ⟨p, hp, e⟩
  · rw [e] at hb'; cases b <;> exact nomatch hb'
  · rw [e] at hb'; cases b <;> exact nomatch hb'
  · exact ⟨n, σ, p, hσ, hp, e ▸ hb'⟩

/-- The observation is not vacuous: `x = 1` answers `0 + 0 = 0`. -/
theorem caseFail_answers_zero :
    KicsLean.answersA caseFail.ctx (fun n s => (caseFail.L n s).toRef) 0 :=
  ⟨2, val (upd (fun _ => gn 0) [0] (gn 1)), AtomPaired.coherent_val _,
    wellTyped_val ((rootsOK_zero (by natOnly_tac caseFail.ctx caseFail.ctxR)).upd_data rfl _),
    by decide +kernel⟩

/-! ## M2: a case on the predecessor nested in a recursive branch -/

/-- The successor branch adds to the predecessor a case on it: the inner case is the recursion's
scrutinee, paired at one target by `Cmp.caseC`. -/
@[logic] def caseNestRec : N :=
  let x : N := free
  match x with
  | .zero => N.zero
  | .succ p => Cleap.Tests.Constraints.add (match p with | .zero => N.succ N.zero | .succ q => q) p

/-- The reader binds the recursion's non-variable argument by `let` (`recCallOf`): the inner case
is a bound term at one target. -/
theorem caseNestRec_reads : source% caseNestRec =
    .let_ .free (.caseNat (.var .here) .nzero
      (.let_ (.caseNat (.var .here) (.succ .nzero) (.var .here))
        (Tm.add (.var .here) (.var (.there .here))))) := rfl

/-- The inner case at fuel `j`: the predecessor's case. -/
abbrev innerT (j : Nat) (p : KicsLean.N.L) : KicsLean.N.L := caseL j (.succ .zero) (fun q => q) p

/-- The successor branch at fuel `j` over the predecessor `p`. -/
abbrev nestTF (j : Nat) (p : KicsLean.N.L) : KicsLean.N.L := addR j (innerT j p) p

theorem caseNestRec_toRef (n : Nat) :
    (caseNestRec.L n s₀).toRef = caseL n .zero (nestTF n) (hl 0) := by
  have hL : IsCaseL caseNestRec.M1.L caseNestRec.M1.G := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hG : IsCaseG caseNestRec.M1.G := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hL₂ : IsCaseL caseNestRec.M2.L caseNestRec.M2.G := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hG₂ : IsCaseG caseNestRec.M2.G := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  simp only [caseNestRec.L, hL.toRef hG, hL₂.toRef hG₂, add_toRef, N.L.toRef_ofRef]
  rfl

/-- The successor branch refines with fuel, in its fuel and predecessor jointly. -/
theorem nestTF_mono : BodyMono nestTF := fun hjk hp =>
  recL_mono_all (fun _ => hp) (fun _ _ hq => .succ hq) hjk
    (caseL_mono_all (Approx.refl _) (fun hq => hq) hjk hp)

/-- **M2, completeness, by hand**: `CmpF.caseF` for the outer case. In its successor branch the
reader binds the inner case by `let` (`recCallOf`), and the inner case's target depends on the
fuel, so the `let` is `CmpF.letF`; the inner case is `Cmp.caseC` at fuel 1, raised to the family
by `Cmp.toF`, and the comparison comes from `caseL_mono_all` and `recL_mono_all`. -/
theorem caseNestRec_cmpF : CmpF caseNestRec.ctx [] .nil (source% caseNestRec)
    fun n => (caseNestRec.L n KicsLean.Supply.root).toRef :=
  CmpF.of_eq (T' := fun n => caseL n .zero (nestTF n) (hl 0)) caseNestRec_toRef
  (CmpF.letC [[0]] (Cmp.toF (n := 0) (Cmp.free (p := [0]) rfl (by decide)))
    (fun _ => .hole (by decide))
    (CmpF.caseF (TZ := fun _ => .zero) (TF := nestTF) []
      (Cmp.var .here) (fun h => suppEnv_get h .here)
      (Cmp.toF (n := 0) Cmp.nzero) (fun _ => Approx.refl _)
      (fun p => CmpF.letF [] (A := fun j => innerT j p) (B := fun j x => addR j x p)
        (Cmp.toF (T := fun j => innerT j p) (n := 1)
          (Cmp.caseC (n := 0) [] (Cmp.var .here) (fun h => suppEnv_get h .here)
            (Cmp.succ Cmp.nzero) (fun _ => Cmp.var .here)))
        (fun h j => Supp.caseL (.succ .zero) (fun _ hq => hq) j (suppEnv_get h .here))
        (fun _ => addV_cmpF .here (.there .here))
        (LetCmp.of_mono (fun h => caseL_mono_all (Approx.refl _) (fun hq => hq) h (Approx.refl _))
          (fun hjk hxy => addR_mono₂ hjk hxy (Approx.refl _))))
      (fun _ _ _ h => nestTF_mono h (Approx.refl _))))

theorem caseNestRec_snd (n : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil (source% caseNestRec) (caseNestRec.L n s₀).toRef := by
  rw [caseNestRec_toRef]
  exact Snd.let_ (t₁ := hl 0) Snd.free
    (Snd.case hσ (Snd.var rfl) Snd.nzero fun p =>
      Snd.let_ (t₁ := innerT n p) (Snd.case hσ (Snd.var rfl) (Snd.succ Snd.nzero) fun _ => Snd.var rfl)
        (addV_snd hσ n rfl rfl))

/-- **M2, the pairing.** -/
theorem caseNestRec_paired : AtomPaired.SourceLevelA caseNestRec.ctx (source% caseNestRec)
    AtomPaired.encNat fun n s => (caseNestRec.L n s).toRef :=
  paired_ofF (fun n σ hσ => caseNestRec_snd n σ hσ) caseNestRec_cmpF
    (by natOnly_tac caseNestRec.ctx caseNestRec.ctxR)

/-! ## L5: the hazard of a recursive scrutinee -/

/-- A recursive scrutinee whose successor branch demands the predecessor. -/
@[logic] def caseHaz : N :=
  let x : N := free
  match Cleap.Tests.Constraints.add x x with
  | .zero => N.zero
  | .succ p => p

theorem caseHaz_reads : source% caseHaz =
    .let_ .free (.caseNat (Tm.add (.var .here) (.var .here)) .nzero (.var .here)) := rfl

/-- The scrutinee's family: `x + x` with `x` the root hole. -/
abbrev TS (n : Nat) : KicsLean.N.L := addR n (hl 0) (hl 0)

/-- The assignment `x = 1`. -/
abbrev σ₁ : Valuation := val (upd (fun _ => gn 0) [0] (gn 1))

/-- **L5, the hazard.** Under `x = 1` the scrutinee `x + x` selects the successor branch at fuel 1
and at fuel 2, but with different predecessors: the one at fuel 1 reads `⊥`, the one at fuel 2
reads `1`, and the branch `p` demands exactly that difference. So the branch at any fuel over the
predecessor selected at fuel 1 reads `⊥`, while the source observes `1`: a proof that fixes the
predecessor where the scrutinee was first covered and then raises only the branch's fuel
(monotonicity in fuel alone) can't reach the observation. The one-fuel prediction
`k ↦ caseL k (TZ k) (TF k) (TS k)` is right: at fuel 2 it reads `1`. -/
theorem caseHaz_hazard :
    (∃ p₁, csel σ₁ (TS 1) = some (some p₁) ∧ pval σ₁ p₁ = .bot) ∧
    (∃ p₂, csel σ₁ (TS 2) = some (some p₂) ∧ pval σ₁ p₂ = Val.ofNat 1) ∧
    pval σ₁ (caseL 2 .zero (fun p => p) (TS 2)) = Val.ofNat 1 ∧
    pval σ₁ (caseL 1 .zero (fun p => p) (TS 1)) = .bot := by
  refine ⟨⟨_, rfl, by decide +kernel⟩, ⟨_, rfl, by decide +kernel⟩, by decide +kernel,
    by decide +kernel⟩

/-! ## L6: the recursive scrutinee paired by `CmpF.caseRec` -/

theorem caseHaz_toRef (n : Nat) :
    (caseHaz.L n s₀).toRef = caseL n .zero (fun p => p) (TS n) := by
  have hL : IsCaseL caseHaz.M1.L caseHaz.M1.G := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hG : IsCaseG caseHaz.M1.G := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  simp only [caseHaz.L, hL.toRef hG, add_toRef, N.L.toRef_ofRef]
  rfl

/-- **L6, completeness**: `CmpF.caseRec` over the scrutinee's family `TS`, which refines
(`recL_mono_all`), with the branch `p` monotone in its argument. -/
theorem caseHaz_cmpF : CmpF caseHaz.ctx [] .nil (source% caseHaz)
    fun n => (caseHaz.L n KicsLean.Supply.root).toRef :=
  CmpF.of_eq (T' := fun n => caseL n .zero (fun p => p) (TS n)) caseHaz_toRef
    (CmpF.letC [[0]] (Cmp.toF (n := 0) (Cmp.free (p := [0]) rfl (by decide)))
      (fun _ => .hole (by decide))
      (CmpF.caseRec (TZ := fun _ => .zero) (TF := fun _ p => p) []
        (addV_cmpF .here .here) (addR_refines _ _)
        (fun h i => Supp.addR i h.1 h.1)
        (Cmp.toF (n := 0) Cmp.nzero) (fun _ => Approx.refl _)
        (fun p => Cmp.toF (T := fun _ => p) (n := 0) (Cmp.var .here)) (fun _ hxy => hxy)))

theorem caseHaz_snd (n : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil (source% caseHaz) (caseHaz.L n s₀).toRef := by
  rw [caseHaz_toRef]
  exact Snd.let_ (t₁ := hl 0) Snd.free
    (Snd.case hσ (addV_snd hσ n rfl rfl) Snd.nzero fun _ => Snd.var rfl)

/-- **L6, the pairing** of the example. -/
theorem caseHaz_paired : AtomPaired.SourceLevelA caseHaz.ctx (source% caseHaz) AtomPaired.encNat
    fun n s => (caseHaz.L n s).toRef :=
  paired_ofF (fun n σ hσ => caseHaz_snd n σ hσ) caseHaz_cmpF
    (by natOnly_tac caseHaz.ctx caseHaz.ctxR)

/-! ## Pins -/

/-- info: 'Cleap.Bridge.CaseRecTests.caseRec_covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms caseRec_covered

/-- info: 'Cleap.Bridge.CaseRecTests.caseFail_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms caseFail_paired

/-- info: 'Cleap.Bridge.CaseRecTests.caseHaz_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms caseHaz_paired

end Cleap.Bridge.CaseRecTests
