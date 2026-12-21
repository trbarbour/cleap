import Cleap.Bridge.PairUnifyGen

/-!
# Cleap.Bridge.SumChoice: `sumTo` at a choice of two targets, reader to target (step K2, part R2)

doc/TASK-K2.md H12, H13; Astra's review of PRs 81–95 (V4, T4).

`sumChoice` is `sumTo`'s body with its target bound by `let` to a choice of `1` and `2`:
`let k := 1 ? 2; let x := free; let y := free; (add x y =:= k) &> x`.

* **H12** (V4 as asked): the joint pairing of `sumChoice`, whose bind guard compares a recursion
  (`add x y`) with a let-bound choice, from the rules alone (`Cmp.choice`, `CmpF.unifyL`,
  `Snd.unifyR`, `add_cmpF`, `add_snd`), through `paired_ofFT`.
* **H13** (T4 as asked): the pairing is stated at `source% sumChoice`, the reader's own term of
  the declaration whose lifted code is the target, with no hand-written source and no copy read in
  its place. `sumChoice_source` shows what the reader gives, by `rfl`, beside `sumToT`'s body.
  `sumTo` itself, with its parameter, stays outside `source%` (closed declarations only); a call
  `sumTo (1 ? 2)` would need the typed open source context described in REPORT-K2.
-/

namespace Cleap.Bridge.SumChoice

open Cleap.Source (Obs Val Tm Total Derives Env Var)
open KicsLean (Valuation Coherent ID)
open Cleap.Std (N)
open Cleap.Tests.AtomSurface
open Cleap.Std (val)
open KicsLean (num)
open PVal PairSound PairComplete PairCompleteF PairUnify PairRec PairRecGen PairUnifyGen
open Cleap.Bridge.AtomPairedGen (s₀ hl toRef_choice2)
open KicsLean.N.L (NoAtom)

@[logic] def sumChoice : N :=
  let k : N := N.succ N.zero <|> N.succ (N.succ N.zero)
  let x : N := free
  let y : N := free
  (Cleap.Std.add x y =:= k) &> x

/-- What the reader gives: the choice bound first, then `sumTo`'s body over it. -/
theorem sumChoice_source : source% sumChoice =
    .let_ (.choice (.succ .nzero) (.succ (.succ .nzero)))
      (.let_ .free (.let_ .free
        (.guard (.eq (Tm.add Cleap.Source.Unknowns.v1 Cleap.Source.Examples.v0) (.var (.there (.there .here))))
          (.var (.there .here))))) := rfl

/-- The target's choice of targets. -/
abbrev kT : KicsLean.N.L :=
  Cleap.choice2 (.prog [0]) (fun _ => .succ .zero) fun _ => .succ (.succ .zero)

theorem kT_noAtom : NoAtom kT :=
  .choice fun
    | 0 => .succ .zero
    | 1 => .succ (.succ .zero)
    | _ + 2 => .fail

theorem kT_natHoles (σ : Valuation) : NatHoles σ kT :=
  .choice fun
    | 0 => .succ .zero
    | 1 => .succ (.succ .zero)
    | _ + 2 => .fail

theorem kT_supp : Supp [[0]] kT :=
  .choice (by decide) fun
    | 0 => .succ .zero
    | 1 => .succ (.succ .zero)
    | _ + 2 => .fail

theorem sumChoice_toRef (n : Nat) : (sumChoice.L n s₀).toRef =
    KicsLean.ensure.L n (KicsLean.unify (Cleap.Supply.site 3 s₀) (addR n (hl 1) (hl 2)) kT) (hl 1) := by
  simp only [sumChoice.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, toRef_choice2,
    _root_.Bool.L.toRef_ofRef, Cleap.Tests.Milestone.unify_eq, add_toRef]
  rfl

theorem sumChoice_snd (n : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil (source% sumChoice) (sumChoice.L n s₀).toRef := by
  rw [sumChoice_toRef]
  exact Snd.let_ (t₁ := kT) (Snd.choice (Snd.succ Snd.nzero) (Snd.succ (Snd.succ Snd.nzero)))
    (Snd.let_ (t₁ := hl 1) Snd.free (Snd.let_ (t₁ := hl 2) Snd.free
      (Snd.unifyR hσ (NoAtom.addR n .hole .hole) kT_noAtom (kT_natHoles σ).decOK
        (add_snd hσ n (hl 1) (hl 2)) (Snd.var (by rfl)) (Snd.var (by rfl)))))

theorem sumChoice_cmpF : CmpF sumChoice.ctx [] .nil (source% sumChoice)
    fun n => (sumChoice.L n KicsLean.Supply.root).toRef := by
  have e : (fun n => (sumChoice.L n KicsLean.Supply.root).toRef) =
      fun n => KicsLean.ensure.L n (KicsLean.unify (Cleap.Supply.site 3 s₀) (addR n (hl 1) (hl 2)) kT)
        (hl 1) := funext sumChoice_toRef
  rw [e]
  exact PairChecked.CmpF.let_ [[0]]
    (Cmp.choice (c := [0]) rfl (by decide) (Cmp.succ Cmp.nzero) (Cmp.succ (Cmp.succ Cmp.nzero))) kT_supp
    (PairChecked.CmpF.let_ [[1]] (Cmp.free (p := [1]) rfl (by decide)) (.hole (by decide))
      (PairChecked.CmpF.let_ [[2]] (Cmp.free (p := [2]) rfl (by decide)) (.hole (by decide))
        (CmpF.unifyL (add_cmpF (hl 1) (hl 2)) (Cmp.var (.there (.there .here)))
          (Cmp.var (.there .here))
          (fun _ k => Supp.addR k (.hole (by decide)) (.hole (by decide)))
          (fun h => h.2.2.1) (fun k => NoAtom.addR k .hole .hole) kT_noAtom)))

/-- **H12, H13.** `sumTo`'s body at a choice of two targets, paired from the rules, at the
reader's own term of the declaration. -/
theorem sumChoice_paired : AtomPaired.SourceLevelA sumChoice.ctx (source% sumChoice)
    AtomPaired.encNat fun n s => (sumChoice.L n s).toRef :=
  paired_ofFT (fun n σ hσ _ => sumChoice_snd n σ hσ) sumChoice_cmpF
    (by natOnly_tac sumChoice.ctx sumChoice.ctxR)

/-- info: 'Cleap.Bridge.SumChoice.sumChoice_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sumChoice_paired

end Cleap.Bridge.SumChoice
