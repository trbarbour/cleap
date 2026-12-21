import Cleap.Bridge.AtomPairedGen

/-!
# Cleap.Bridge.GuardSupp: a guard inside a let-bound term (step K2, part R1)

doc/TASK-K2.md W12, H11. `Supp` (`Cleap.Bridge.PairComplete`) now has a guard case: a guarded
term reads the roots its constraint reads (a binding's ID and alias target, an atom's IDs) and
those its continuation reads. So the completeness rule for `let` (`Cmp.let_`), which asks for
the support of the bound term, accepts a bound term that carries an atom guard.

* `letGuard`: `let x := free; let y := atom!(x ≤ 2) &> x; succ y`. Its bound term `y` is, in the
  target, a guard on `x ≤ 2` over the hole of `x`; its support is `[[0]]`, `x`'s root
  (`letGuard_supp`).
* `letGuard_paired`: the pairing, from the rules, through `paired_of`.
-/

namespace Cleap.Bridge.GuardSupp

open Cleap.Source (Obs Val Tm Total Derives Env)
open KicsLean (Valuation Coherent ID)
open Cleap.Std (N)
open Cleap.Std (val)
open KicsLean (num)
open PVal PairSound PairComplete
open Cleap.Bridge.AtomPairedGen (s₀ hl ops1)

theorem toRef_succ (a : N.L) : (N.L.succ a).toRef = KicsLean.N.L.succ a.toRef := rfl

@[logic] def letGuard : N := let x : N := free; let y : N := atom!(x ≤ 2) &> x; N.succ y

theorem letGuard_snd (n : Nat) (σ : Valuation) :
    Snd σ .nil (source% letGuard) (letGuard.L n s₀).toRef := by
  simp only [letGuard.L, toRef_succ, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef]
  exact Snd.let_ (t₁ := hl 0) Snd.free
    (Snd.let_ (t₁ := KicsLean.ensure.L n (KicsLean.linAtom (Cleap.Supply.site 1 s₀) .le [(1, hl 0)] (-2)) (hl 0))
      (Snd.atom (rel := .le) (ops1 1 (by rfl)) (Snd.var (by rfl))) (Snd.succ (Snd.var (by rfl))))

/-- **H11**: the let-bound term is a guard, supported by `x`'s root. -/
theorem letGuard_supp (s : KicsLean.Supply) :
    Supp ([] ++ [[0]]) (KicsLean.ensure.L 1 (KicsLean.linAtom s .le [(1, hl 0)] (-2)) (hl 0)) :=
  .guard (by decide) (.hole (by decide))

theorem letGuard_cmp :
    Cmp letGuard.ctx [] .nil (source% letGuard) (letGuard.L 1 s₀).toRef := by
  simp only [letGuard.L, toRef_succ, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef]
  exact Cmp.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
    (Cmp.let_ [] (t₁ := KicsLean.ensure.L 1 (KicsLean.linAtom (Cleap.Supply.site 1 s₀) .le [(1, hl 0)] (-2)) (hl 0))
      (Cmp.atom (Cmp.var .here)) (letGuard_supp _) (Cmp.succ (Cmp.var .here)))

/-- **H11, the pairing** with a guard inside a let-bound term. -/
theorem letGuard_paired : AtomPaired.SourceLevelA letGuard.ctx (source% letGuard)
    AtomPaired.encNat fun n s => (letGuard.L n s).toRef :=
  paired_of (fun n σ _ => letGuard_snd n σ) letGuard_cmp (by natOnly_tac letGuard.ctx letGuard.ctxR)

/-- info: 'Cleap.Bridge.GuardSupp.letGuard_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms letGuard_paired

end Cleap.Bridge.GuardSupp
