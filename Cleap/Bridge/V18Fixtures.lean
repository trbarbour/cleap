import Cleap.Bridge.V10Tests

/-!
# Cleap.Bridge.V18Fixtures: the validator's verdicts as text, shared by the tests of steps V18 to V21

Moved out of `Cleap.Bridge.V18Tests` in step I14.3, with their names: V18's T2 reads the environment of
the whole audit, and the later tests, which only print verdicts, waited for it (E6).
-/

namespace Cleap.Bridge.V18Tests

open Lean Meta Elab Command
open Cleap.Bridge.Regions
open Cleap.Meta.PairGen (Verdict validateBody validateDecl productionVerdict findRecordIn recordOfRun
  bodyDeclOf)
open Cleap.Bridge.V10Tests
open KicsLean (Supply)
open Cleap.Std (N)

/-- The record of unit `u`, from the lifter's records, by its key. -/
def recordOf (u : Name) : MetaM Record := do
  let D := bodyDeclOf (← getEnv) u
  match ← Cleap.Meta.PairGen.findRecord D with
  | .error v => throwError m!"no record for `{u}`: {repr v}"
  | .ok (k, rec) =>
    match recordOfRun k.unit rec with
    | .ok r => return r
    | .error c => throwError m!"no record for `{u}`: {c.text}"

open KicsLean.NonDet in
/-- **A swapped receiver**: `addC`'s level with its two sub-supplies exchanged, the allocation at
`site 0 s` and the recursive call at `site 1 s`. The same uses, at exchanged places. -/
def mutSwap.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' => Cleap.choice2 (Cleap.Supply.idAt 0 s) (fun _ => (mutSwap.G k lvl (Cleap.Supply.site 1 s) y x').succ)
      fun _ => N.L.zero
  | .choice i ars alts => choice i ars fun j => mutSwap.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutSwap.G k lvl s y x')
  | .cut => cut

/-- The verdict on a body against the record of unit `u`. -/
def against (D : Name) (u : Name) : MetaM Verdict := do
  validateBody D (← recordOf u)

/-- The verdict as a short phrase, with its reason. -/
def verdictLine : Verdict → String
  | .accept => "accepts"
  | .refuse why => s!"refuses ({why})"
  | .noRecord c => s!"has no record ({c.text})"

end Cleap.Bridge.V18Tests
