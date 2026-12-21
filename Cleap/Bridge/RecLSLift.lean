import Cleap.Bridge.RecSupply
import Cleap.Bridge.PairRecRules
library_module bridge

/-!
# Cleap.Bridge.RecLSLift: the lift of an allocating recursion is the model (step V10.1)

doc/TASK-V10.md H1, L1. Step V8 wrote the reference form of a recursion over a supply by hand
(`AllocRec.recLS`) and observed, by inspection, that the generator's lift has its layout
(REPORT-V8 F5). This module turns the observation into a theorem: from the defining equations of
the generated lift (`IsRecGS`, `IsRecLS` in `Cleap.Bridge.PairRecRules`, each field `rfl` for a
generated function), `(f.L n s … x …).toRef = recLS z' st' n s x.toRef` for **every** fuel, supply
and argument, by structural induction, as `IsRecP.toRef` without a supply.

The declarations live in `Cleap.Bridge.PairRecGen` beside `IsRecL.toRef` and `IsRecP.toRef`.
The generated proof (`Cleap.Meta.PairGen.recToRefS`) instantiates `IsRecLS.toRef` with every field
`rfl`; one lemma serves every recursion of this shape (one fixed parameter, structural on a
number, the step's allocation drawn from the step's supply).
-/

namespace Cleap.Bridge.PairRecGen

open Cleap.Std (N)
open Cleap.Bridge.AllocRec (recGS recLS StepS)

/-- One level, through `toRef`: the generated level is `recGS` at every supply. -/
theorem IsRecGS.toRefG {P : Type}
    {G : (KicsLean.Supply → P → N.L → N.L) → Nat → KicsLean.Supply → P → N.L → N.L}
    {z : Nat → P → N.L} {st : Nat → KicsLean.Supply → P → N.L → N.L → N.L} (hG : IsRecGS G z st)
    {z' : Nat → P → KicsLean.N.L}
    {st' : Nat → KicsLean.Supply → P → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}
    (hz : ∀ n b, (z n b).toRef = z' n b)
    (hst : ∀ n s b p q, (st n s b p q).toRef = st' n s b p.toRef q.toRef)
    (k : KicsLean.Supply → P → N.L → N.L) (k' : KicsLean.Supply → KicsLean.N.L → KicsLean.N.L)
    (n : Nat) (b : P) (hk : ∀ s t, (k s b t).toRef = k' s t.toRef) :
    ∀ (s : KicsLean.Supply) (x : N.L),
      (G k n s b x).toRef = recGS k' (z' n b) (fun s => st' n s b) s x.toRef
  | s, .zero => by rw [hG.zero]; exact hz n b
  | s, .succ p => by
    rw [hG.succ, hst, IsRecGS.toRefG hG hz hst k k' n b hk (Cleap.Supply.site 0 s) p]; rfl
  | s, .choice i ars alts => by
    rw [hG.choice, Cleap.Tests.Milestone.toRef_hom.choice]
    show KicsLean.NonDet.choice i ars _ = KicsLean.NonDet.choice i ars _
    congr 1; funext j; exact IsRecGS.toRefG hG hz hst k k' n b hk s (alts j)
  | s, .fail => by rw [hG.fail]; exact Cleap.Tests.Milestone.toRef_hom.fail
  | s, .hole i => by
    rw [hG.hole]
    show (N.L.narrow i (k s b)).toRef = KicsLean.N.L.narrow i (k' s)
    unfold N.L.narrow KicsLean.N.L.narrow
    rw [Cleap.Tests.Milestone.toRef_hom.choice]
    congr 1; funext q
    rcases q with _ | _ | q
    · exact hk _ _
    · exact hk _ _
    · exact Cleap.Tests.Milestone.toRef_hom.fail
  | s, .guard g c x => by
    rw [hG.guard, Cleap.Tests.Milestone.toRef_hom.guard,
      IsRecGS.toRefG hG hz hst k k' n b hk s x]; rfl
  | s, .cut => by rw [hG.cut]; exact Cleap.Tests.Milestone.toRef_hom.cut

/-- **H1, the equation.** A generated recursion with a supply is the model `recLS` at its own
zero branch and step, through `toRef`, for every fuel, supply, parameter and scrutinee. -/
theorem IsRecLS.toRef {P : Type} {L : Nat → KicsLean.Supply → P → N.L → N.L}
    {G : (KicsLean.Supply → P → N.L → N.L) → Nat → KicsLean.Supply → P → N.L → N.L}
    {z : Nat → P → N.L} {st : Nat → KicsLean.Supply → P → N.L → N.L → N.L}
    (hL : IsRecLS L G) (hG : IsRecGS G z st) {z' : Nat → P → KicsLean.N.L}
    {st' : Nat → KicsLean.Supply → P → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}
    (hz : ∀ n b, (z n b).toRef = z' n b)
    (hst : ∀ n s b p q, (st n s b p q).toRef = st' n s b p.toRef q.toRef) :
    ∀ (n : Nat) (s : KicsLean.Supply) (b : P) (x : N.L),
      (L n s b x).toRef = recLS (fun n => z' n b) (fun n s => st' n s b) n s x.toRef
  | 0, s, b, x => by
    rw [hL.zero]
    exact hG.toRefG hz hst _ _ 0 b (fun _ _ => Cleap.Tests.Milestone.toRef_hom.cut) s x
  | n + 1, s, b, x => by
    rw [hL.succ]
    exact hG.toRefG hz hst _ _ (n + 1) b (fun s' t => IsRecLS.toRef hL hG hz hst n s' b t) s x

end Cleap.Bridge.PairRecGen
