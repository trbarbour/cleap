import Cleap.Bridge.AtomPairedGen
import Cleap.Bridge.PairCompleteF

/-!
# Cleap.Bridge.AtomPairedGenF: the eight pairings of step N4 through `paired_ofF` (step V2.1, V2)

doc/TASK-V2.md, V2: `paired_ofF` subsumes `paired_of`. Each of the eight pairings of
`Cleap.Bridge.AtomPairedGen` follows from its unchanged soundness and one-fuel completeness
lemmas, through `Cmp.toF`, with the same statement.
-/

namespace Cleap.Bridge.AtomPairedGen

open Cleap.Std (N)
open Cleap.Tests.AtomSurface
open Cleap.Std (val)
open KicsLean (num)
open PVal PairSound PairComplete PairCompleteF

theorem two_pairedF : AtomPaired.SourceLevelA twoGuards.ctx (source% twoGuards)
    AtomPaired.encNat fun n s => (twoGuards.L n s).toRef :=
  paired_ofF (fun n σ _ => two_snd n σ) (Cmp.toF (two_cmp 1))
    (by natOnly_tac twoGuards.ctx twoGuards.ctxR)

theorem between_pairedF : AtomPaired.SourceLevelA between.ctx (source% between)
    AtomPaired.encNat fun n s => (between.L n s).toRef :=
  paired_ofF (fun n σ _ => between_snd n σ) (Cmp.toF (between_cmp 1))
    (by natOnly_tac between.ctx between.ctxR)

theorem rep1_pairedF : AtomPaired.SourceLevelA rep1.ctx (source% rep1)
    AtomPaired.encNat fun n s => (rep1.L n s).toRef :=
  paired_ofF (fun n σ _ => rep1_snd n σ) (Cmp.toF (rep1_cmp 1)) (by natOnly_tac rep1.ctx rep1.ctxR)

theorem rep2_pairedF : AtomPaired.SourceLevelA rep2.ctx (source% rep2)
    AtomPaired.encNat fun n s => (rep2.L n s).toRef :=
  paired_ofF (fun n σ _ => rep2_snd n σ) (Cmp.toF (rep2_cmp 1)) (by natOnly_tac rep2.ctx rep2.ctxR)

theorem gt_pairedF : AtomPaired.SourceLevelA gt.ctx (source% gt)
    AtomPaired.encNat fun n s => (gt.L n s).toRef :=
  paired_ofF (fun n σ _ => gt_snd n σ) (Cmp.toF (gt_cmp 1)) (by natOnly_tac gt.ctx gt.ctxR)

theorem evens_pairedF : AtomPaired.SourceLevelA evens.ctx (source% evens)
    AtomPaired.encNat fun n s => (evens.L n s).toRef :=
  paired_ofF (fun n σ _ => evens_snd n σ) (Cmp.toF (evens_cmp 1))
    (by natOnly_tac evens.ctx evens.ctxR)

theorem predAtom_pairedF : AtomPaired.SourceLevelA predAtom.ctx (source% predAtom)
    AtomPaired.encNat fun n s => (predAtom.L n s).toRef :=
  paired_ofF (fun n σ hσ => predAtom_snd n σ hσ) (Cmp.toF (predAtom_cmp 0))
    (by natOnly_tac predAtom.ctx predAtom.ctxR)

theorem letChoice_pairedF : AtomPaired.SourceLevelA letChoice.ctx (source% letChoice)
    AtomPaired.encNat fun n s => (letChoice.L n s).toRef :=
  paired_ofF (fun n σ hσ => letChoice_snd n σ hσ) (Cmp.toF (letChoice_cmp 0))
    (by natOnly_tac letChoice.ctx letChoice.ctxR)

/-- info: 'Cleap.Bridge.AtomPairedGen.letChoice_pairedF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms letChoice_pairedF

end Cleap.Bridge.AtomPairedGen
