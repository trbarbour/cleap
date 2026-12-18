import Cleap.Bridge.PairGenRules
import Cleap.Bridge.S5Call5

/-!
# Cleap.Bridge.PairGenDryRun: `call5`'s completeness from generic lemmas only (step V4)

The hand dry run of Fable's V4 plan: `call5_cmpF` re-proved with explicit families and only the
rules and generic lemmas the generator will use: none of `addV_cmpF`, `letCmp_add₂`,
`Supp.addR`, `addR_refines`. This is the proof term the generator emits, written once by hand.
-/

namespace Cleap.Bridge.PairGenDryRun

open Cleap.Source (Tm)
open KicsLean.N.L (Approx)
open PairComplete PairCompleteF PairRec PairRecGen PairLetF PairGenRules
open Cleap.Bridge.AtomPairedGen (hl)

/-- The step of `b + b`: the successor of the recursive result. -/
abbrev stS : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L := fun _ _ r => .succ r

theorem call5_cmpF' : CmpF Cleap.Bridge.LetFuelCall.call5.ctx [] .nil (source% Cleap.Bridge.LetFuelCall.call5)
    fun n => (Cleap.Bridge.LetFuelCall.call5.L n KicsLean.Supply.root).toRef :=
  CmpF.of_eq (T' := fun k => (fun j x => recL (fun _ => x) stS j x)
      k ((fun n => recL (fun _ => hl 0) stS n (hl 0)) k)) (fun n => Cleap.Bridge.LetFuelCall.call5_toRef n)
    (CmpF.letC [[0]] (Cmp.toF (n := 0) (Cmp.free (p := [0]) rfl (by decide)))
      (fun _ => .hole (by decide))
      (CmpF.letF [] (A := fun n => recL (fun _ => hl 0) stS n (hl 0))
        (B := fun j x => recL (fun _ => x) stS j x)
        (CmpF.recNat [] (Cmp.var .here) (fun h => PairRoute.suppEnv_get h .here)
          (Cmp.toF (n := 0) (Cmp.var .here)) (fun _ => Approx.refl _)
          (fun h _ => PairRoute.suppEnv_get h .here)
          (fun _ _ => PairRecGen.CmpF.succ (Cmp.toF (n := 0) (Cmp.var .here)))
          (fun _ _ _ _ _ hq => .succ hq) (fun {_ _} _ {_ _} _ hq => .succ hq))
        (fun h i => Supp.recL (fun _ => PairRoute.suppEnv_get h .here) (fun _ _ _ _ hq => .succ hq) i
          (PairRoute.suppEnv_get h .here))
        (fun _ => CmpF.recNat [] (Cmp.var .here) (fun h => PairRoute.suppEnv_get h .here)
          (Cmp.toF (n := 0) (Cmp.var .here)) (fun _ => Approx.refl _)
          (fun h _ => PairRoute.suppEnv_get h .here)
          (fun _ _ => PairRecGen.CmpF.succ (Cmp.toF (n := 0) (Cmp.var .here)))
          (fun _ _ _ _ _ hq => .succ hq) (fun {_ _} _ {_ _} _ hq => .succ hq))
        (LetCmp.of_mono
          (fun h => recL_mono_all (fun _ => Approx.refl _) (fun _ _ hq => .succ hq) h
            (Approx.refl _))
          (fun hjk hxy => recL_mono_all (fun _ => hxy) (fun _ _ hq => .succ hq) hjk hxy))))

/-- The dry run proves the hand proof's statement. -/
example : call5_cmpF' = Cleap.Bridge.LetFuelCall.call5_cmpF := rfl

end Cleap.Bridge.PairGenDryRun
