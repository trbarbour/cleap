import Cleap.Bridge.PairChecked
import Cleap.Bridge.AtomPairedGen
import Cleap.Bridge.Encoding
import Cleap.Bridge.CheckedPaired
import Cleap.Tests.Precondition

/-!
# Cleap.Bridge.PairCheckedEx: the checked examples of step N3, paired from the rules (step E3.2)

doc/TASK-E3.md H2: examples import the library. These pairings were proved in the rule module
`Cleap.Bridge.PairChecked`, which therefore imported the example modules
`Cleap.Bridge.CheckedPaired` and `Cleap.Tests.Precondition`. They keep their names (H3), under
`Cleap.Bridge.PairChecked`.

* `twoMinusOne_pairedA` (exactly 1) and `afbF_pairedA`, `afbf_pairedA` (empty), the last two in
  the two operational orders.
-/

namespace Cleap.Bridge.PairChecked

open Cleap.Source (Val Total Tm Derives Env Var Ctx Obs Le Op2)
open KicsLean (Valuation Coherent ID GTerm choose)
open Cleap.Std (val)
open KicsLean (num)
open PVal PairSound PairComplete PairCompleteF

/-! ## The checked examples of step N3, paired from the rules -/

section Examples

open Cleap.Std (N)
open Cleap.Source.Checked (afbfT twoMinusOneT)
open Cleap.Bridge.AtomPairedGen (s₀)

/-- The result continuation of `monus` on the reference type. -/
def monusK (a b : Nat) : KicsLean.N.L := if b ≤ a then KicsLean.N.L.ofNat (a - b) else .fail

theorem pval_ofNat (σ : Valuation) : ∀ k, pval σ (KicsLean.N.L.ofNat k) = Val.ofNat k
  | 0 => rfl
  | k + 1 => by show Val.succ _ = Val.succ _; rw [pval_ofNat σ k]

theorem monusK_res : ChkRes .monus monusK := by
  intro σ a b
  by_cases h : b ≤ a
  · have e : Op2.eval .monus a b = some (a - b) := ite_eq_left h
    refine ⟨fun h' => (by rw [e] at h'; cases h'), fun k hk => ?_⟩
    rw [e] at hk; cases hk
    show pval σ (if b ≤ a then _ else _) = _
    rw [ite_eq_left h, pval_ofNat]
  · have e : Op2.eval .monus a b = none := ite_eq_right h
    refine ⟨fun _ => ?_, fun k hk => (by rw [e] at hk; cases hk)⟩
    show pval σ (if b ≤ a then _ else _) = _
    rw [ite_eq_right h]; rfl

/-- `2 − 1`: the generated program is the checked conditional in the callee's order. -/
theorem twoMinusOne_chk (m : Nat) :
    (Cleap.Bridge.CheckedPaired.twoMinusOne.L m).toRef =
      chk m (.succ (.succ .zero)) (.succ .zero) monusK := by
  cases m <;> rfl

theorem twoMinusOne_snd (m : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil twoMinusOneT (Cleap.Bridge.CheckedPaired.twoMinusOne.L m).toRef := by
  rw [twoMinusOne_chk]
  exact Snd.let_ (t₁ := .succ (.succ .zero)) (Snd.succ (Snd.succ Snd.nzero))
    (Snd.let_ (t₁ := .succ .zero) (Snd.succ Snd.nzero) (Snd.checked hσ m rfl rfl monusK_res))

theorem twoMinusOne_cmpF : CmpF Cleap.Bridge.CheckedPaired.twoMinusOne.ctx [] .nil twoMinusOneT
    fun m => (Cleap.Bridge.CheckedPaired.twoMinusOne.L m).toRef := by
  rw [funext twoMinusOne_chk]
  exact CmpF.let_ [] (Cmp.succ (Cmp.succ Cmp.nzero)) (.succ (.succ .zero))
    (CmpF.let_ [] (Cmp.succ Cmp.nzero) (.succ .zero) (CmpF.checked (.there .here) .here monusK_res))

/-- **V5: `2 − 1` paired from the rules** (exactly 1). -/
theorem twoMinusOne_pairedA : AtomPaired.SourceLevelA Cleap.Bridge.CheckedPaired.twoMinusOne.ctx
    twoMinusOneT AtomPaired.encNat fun n _ => (Cleap.Bridge.CheckedPaired.twoMinusOne.L n).toRef :=
  paired_ofF (fun n σ hσ => twoMinusOne_snd n σ hσ) twoMinusOne_cmpF
    (fun p s h => by
      simp only [Cleap.Bridge.CheckedPaired.twoMinusOne.ctx,
        Cleap.Bridge.CheckedPaired.twoMinusOne.ctxR] at h
      split at h <;> cases h)

/-- `afbF` (the callee takes the failed `b` first) is the checked conditional in the other order. -/
theorem afbF_chk (m : Nat) :
    (Cleap.Bridge.CheckedPaired.afbF.L m s₀).toRef = chkR m (.hole (.prog [0])) .fail monusK := by
  rw [Cleap.Bridge.CheckedPaired.afbF_fail]; unfold chkR; rw [known_fail]; rfl

/-- `aFreeBFails` (the callee takes the free `a` first) is the checked conditional in the
callee's order. -/
theorem afbf_chk (m : Nat) :
    (Cleap.Tests.Precondition.aFreeBFails.L m s₀).toRef = chk m (.hole (.prog [0])) .fail monusK := by
  rw [Cleap.Bridge.CheckedPaired.toRef_afbf]; unfold chk
  congr 1; funext a; rw [known_fail]; rfl

theorem afbf_snd (m : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil afbfT (Cleap.Tests.Precondition.aFreeBFails.L m s₀).toRef := by
  rw [afbf_chk]
  exact Snd.let_ (t₁ := .hole (.prog [0])) Snd.free
    (Snd.let_ (t₁ := .fail) Snd.failed (Snd.checked hσ m rfl rfl monusK_res))

theorem afbF_snd (m : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil afbfT (Cleap.Bridge.CheckedPaired.afbF.L m s₀).toRef := by
  rw [afbF_chk]
  exact Snd.let_ (t₁ := .hole (.prog [0])) Snd.free
    (Snd.let_ (t₁ := .fail) Snd.failed (Snd.checkedR hσ m rfl rfl monusK_res))

theorem afbf_cmpF : CmpF Cleap.Tests.Precondition.aFreeBFails.ctx [] .nil afbfT
    fun m => (Cleap.Tests.Precondition.aFreeBFails.L m s₀).toRef := by
  rw [funext afbf_chk]
  exact CmpF.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
    (CmpF.let_ [] Cmp.failed .fail (CmpF.checked (.there .here) .here monusK_res))

theorem afbF_cmpF : CmpF Cleap.Bridge.CheckedPaired.afbF.ctx [] .nil afbfT
    fun m => (Cleap.Bridge.CheckedPaired.afbF.L m s₀).toRef := by
  rw [funext afbF_chk]
  exact CmpF.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
    (CmpF.let_ [] Cmp.failed .fail (CmpF.checkedR (.there .here) .here monusK_res))

/-- **V5: both operational orders pair with `afbfT` from the same rules** (D35: the order is
operational; `CheckedPaired.d35_order_operational` shows the flags differ). -/
theorem afbf_pairedA : AtomPaired.SourceLevelA Cleap.Tests.Precondition.aFreeBFails.ctx afbfT
    AtomPaired.encNat fun n s => (Cleap.Tests.Precondition.aFreeBFails.L n s).toRef :=
  paired_ofF (fun n σ hσ => afbf_snd n σ hσ) afbf_cmpF
    (by natOnly_tac Cleap.Tests.Precondition.aFreeBFails.ctx Cleap.Tests.Precondition.aFreeBFails.ctxR)

theorem afbF_pairedA : AtomPaired.SourceLevelA Cleap.Bridge.CheckedPaired.afbF.ctx afbfT
    AtomPaired.encNat fun n s => (Cleap.Bridge.CheckedPaired.afbF.L n s).toRef :=
  paired_ofF (fun n σ hσ => afbF_snd n σ hσ) afbF_cmpF
    (by natOnly_tac Cleap.Bridge.CheckedPaired.afbF.ctx Cleap.Bridge.CheckedPaired.afbF.ctxR)

end Examples

/-! ## Pins -/

/-- info: 'Cleap.Bridge.PairChecked.twoMinusOne_pairedA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms twoMinusOne_pairedA

/-- info: 'Cleap.Bridge.PairChecked.afbf_pairedA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms afbf_pairedA

/-- info: 'Cleap.Bridge.PairChecked.afbF_pairedA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms afbF_pairedA

end Cleap.Bridge.PairChecked
