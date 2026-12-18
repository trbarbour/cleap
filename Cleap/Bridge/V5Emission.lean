import Cleap.Meta.PairGen
import Cleap.Bridge.S5Call5

/-!
# V5.2: independent emission (J1, J2, J3, J8)

Tests of the three requests and the diagnostic, each on a query of its own:

* **G4 / I5.** A case whose scrutinee recurs has a soundness half and no completeness half:
  `#logic_pairing_snd` emits `q.T`, `q.toRef_eq` and `q.snd`; `#logic_claims` then registers
  `certified` and `sound`, and names the refusal that leaves `covered` absent.
* **G5.** `call5M` against `call5`'s term emits no half in any mode, and leaves nothing behind.
* **I3.** A shared target that doesn't match the present declaration is refused, not reused.
* **J1.** The two halves, requested one after the other, share one target (checked, not trusted).
* **J8.** The diagnostic `#logic_pairing?` emits nothing.
-/

open Cleap.Tests (N)
open Cleap.Tests.N

namespace Cleap.Bridge.V5Emission

/-- Whether each name is declared. -/
def present (ns : List Lean.Name) : Lean.MetaM (List (Lean.Name × Bool)) := do
  let env ← Lean.getEnv
  return ns.map fun n => (n, env.contains n)

/-! ## G4, I5: soundness alone -/

/-- A case whose scrutinee recurs: the soundness half exists, the completeness half doesn't (the
emitter has stage one of `CmpF.case` only; step V6.4, W6). Until step V6.4 this test used a case
whose successor branch recurs, which is now paired. -/
@[logic] def caseScrut : N :=
  let x : N := free
  match Cleap.Tests.Constraints.add x x with
  | .zero => N.zero
  | .succ p => p

/--
info: #logic_pairing? Cleap.Bridge.V5Emission.caseScrut:
  soundness (snd): available
  completeness (cmpF): refused: #logic_pairing: a case at [1] whose scrutinee recurs:
  (Source.Tm.var Source.Var.here).recNat (Source.Tm.var Source.Var.here) (Source.Tm.var Source.Var.here).succ
its target depends on the fuel; the emitter has stage one only (`CmpF.caseF`), and a recursive scrutinee is refused by name (step V6, W6)
-/
#guard_msgs in
#logic_pairing? caseScrut

/--
info: Cleap.Bridge.V5Emission.caseScrut.snd: 10 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.case ×1, Cleap.Bridge.PairRec.Snd.recNat ×1, Cleap.Bridge.PairSound.Snd.var ×4, Cleap.Bridge.PairSound.Snd.succ ×1, Cleap.Bridge.PairSound.Snd.nzero ×1
reference forms: [Cleap.Tests.Constraints.add.toRef_rec, Cleap.Bridge.V5Emission.caseScrut.M1.toRef_case]
-/
#guard_msgs in
#logic_pairing_snd caseScrut

/--
info: [(Cleap.Bridge.V5Emission.caseScrut.T, true),
 (Cleap.Bridge.V5Emission.caseScrut.toRef_eq, true),
 (Cleap.Bridge.V5Emission.caseScrut.snd, true),
 (Cleap.Bridge.V5Emission.caseScrut.cmpF, false)]
-/
#guard_msgs in
run_meta do
  Lean.logInfo m!"{← present [`Cleap.Bridge.V5Emission.caseScrut.T,
    `Cleap.Bridge.V5Emission.caseScrut.toRef_eq, `Cleap.Bridge.V5Emission.caseScrut.snd,
    `Cleap.Bridge.V5Emission.caseScrut.cmpF]}"

/--
info: #logic_claims Cleap.Bridge.V5Emission.caseScrut:
  covered: absent (missing [Cleap.Bridge.V5Emission.caseScrut.cmpF]; the completeness half is refused: #logic_pairing: a case at [1] whose scrutinee recurs:
  (Source.Tm.var Source.Var.here).recNat (Source.Tm.var Source.Var.here) (Source.Tm.var Source.Var.here).succ
its target depends on the fuel; the emitter has stage one only (`CmpF.caseF`), and a recursive scrutinee is refused by name (step V6, W6))
  correct: absent (needs all three claims)
  certified: Cleap.Bridge.V5Emission.caseScrut.certified, registered
  sound: Cleap.Bridge.V5Emission.caseScrut.sound, registered
-/
#guard_msgs in
#logic_claims caseScrut

/--
info: Cleap.Bridge.V5Emission.caseScrut: program Cleap.Bridge.V5Emission.caseScrut.L; typing context: generated (Cleap.Bridge.V5Emission.caseScrut.ctx); reading: binding
  certified: Cleap.Bridge.V5Emission.caseScrut.certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.V5Emission.caseScrut.typed`, generated); evidence by hand: [Cleap.Bridge.V5Emission.caseScrut.certified]; generated: [Cleap.Bridge.V5Emission.caseScrut.good, Cleap.Bridge.V5Emission.caseScrut.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.V5Emission.caseScrut.good`, `Cleap.Bridge.V5Emission.caseScrut.typed`; counts: generated 2, reusable 0, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.V5Emission.caseScrut.typed`): propext + Quot.sound
  covered: not registered
  sound: Cleap.Bridge.V5Emission.caseScrut.sound; specification: the reader's term `source% Cleap.Bridge.V5Emission.caseScrut` with the registered encoding; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; reading: binding; evidence by hand: [Cleap.Bridge.V5Emission.caseScrut.sound, Cleap.Bridge.PairRoute.sourceSound_of_snd, Cleap.Bridge.instFaithfulNNat]; generated: [Cleap.Bridge.V5Emission.caseScrut.good, Cleap.Bridge.V5Emission.caseScrut.typed, Cleap.Bridge.V5Emission.caseScrut.snd]; kind: a theorem about this query; counts: generated 3, reusable 2, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record caseScrut

/--
info: 'Cleap.Bridge.V5Emission.caseScrut.sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms caseScrut.sound

/-! ## G5: `call5M` against `call5`'s term, in every mode -/

/--
error: #logic_pairing: the generated program does not match its source term: predicted
  KicsLean.N.L.hole (KicsLean.ID.prog ?m.1)
but the program has
  (KicsLean.NonDet.hole (Supply.idAt 1 KicsLean.Supply.root)).toRef
the prediction of the source subterm at [0, 0, 1]:
  Source.Tm.var Source.Var.here
?m.1 is the root allocated at [0] (one unknown or choice of the source, shared by every use of its variable)
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.S5Call5.call5M from Cleap.Bridge.LetFuelCall.call5

/--
error: #logic_pairing: the generated program does not match its source term: predicted
  KicsLean.N.L.hole (KicsLean.ID.prog ?m.1)
but the program has
  (KicsLean.NonDet.hole (Supply.idAt 1 KicsLean.Supply.root)).toRef
the prediction of the source subterm at [0, 0, 1]:
  Source.Tm.var Source.Var.here
?m.1 is the root allocated at [0] (one unknown or choice of the source, shared by every use of its variable)
-/
#guard_msgs in
#logic_pairing_snd Cleap.Bridge.S5Call5.call5M from Cleap.Bridge.LetFuelCall.call5

/--
error: #logic_pairing: the generated program does not match its source term: predicted
  KicsLean.N.L.hole (KicsLean.ID.prog ?m.1)
but the program has
  (KicsLean.NonDet.hole (Supply.idAt 1 KicsLean.Supply.root)).toRef
the prediction of the source subterm at [0, 0, 1]:
  Source.Tm.var Source.Var.here
?m.1 is the root allocated at [0] (one unknown or choice of the source, shared by every use of its variable)
-/
#guard_msgs in
#logic_pairing_cmpF Cleap.Bridge.S5Call5.call5M from Cleap.Bridge.LetFuelCall.call5

-- The diagnostic reads `call5M` against its own term: both halves are available there, and the
-- check against `call5`'s term above left nothing behind.
/--
info: #logic_pairing? Cleap.Bridge.S5Call5.call5M:
  soundness (snd): available
  completeness (cmpF): available
-/
#guard_msgs in
#logic_pairing? Cleap.Bridge.S5Call5.call5M

/--
info: [(Cleap.Bridge.S5Call5.call5M.T, false),
 (Cleap.Bridge.S5Call5.call5M.toRef_eq, false),
 (Cleap.Bridge.S5Call5.call5M.snd, false),
 (Cleap.Bridge.S5Call5.call5M.cmpF, false)]
-/
#guard_msgs in
run_meta do
  Lean.logInfo m!"{← present [`Cleap.Bridge.S5Call5.call5M.T,
    `Cleap.Bridge.S5Call5.call5M.toRef_eq, `Cleap.Bridge.S5Call5.call5M.snd,
    `Cleap.Bridge.S5Call5.call5M.cmpF]}"

/-! ## J1: the halves one after the other share one target -/

/-- Twice an unknown. -/
@[logic] def dblFree : N :=
  let x : N := free
  Cleap.Tests.Constraints.add x x

/--
info: Cleap.Bridge.V5Emission.dblFree.cmpF: 13 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×3, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRec.CmpF.recNat ×1, Cleap.Bridge.PairComplete.Cmp.var ×3, Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairComplete.Supp.succ ×1, KicsLean.N.L.Approx.succ ×1
reference forms: [Cleap.Tests.Constraints.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing_cmpF dblFree

/--
info: Cleap.Bridge.V5Emission.dblFree.snd: 7 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairRec.Snd.recNat ×1, Cleap.Bridge.PairSound.Snd.var ×3, Cleap.Bridge.PairSound.Snd.succ ×1
reference forms: [Cleap.Tests.Constraints.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing_snd dblFree

/--
error: #logic_pairing: `Cleap.Bridge.V5Emission.dblFree.snd` already exists; the generator does not overwrite or reuse it
-/
#guard_msgs in
#logic_pairing_snd dblFree

/-! ## I3: a copied target is rechecked and refused -/

/-- One unknown. -/
@[logic] def cpyA : N := free
/-- The successor of one unknown: a different body. -/
@[logic] def cpyB : N := N.succ free

/--
info: Cleap.Bridge.V5Emission.cpyA.snd: 1 rule applications: Cleap.Bridge.PairSound.Snd.free ×1
reference forms: []
-/
#guard_msgs in
#logic_pairing_snd cpyA

-- A copy of `cpyA`'s target, recorded as generated under `cpyB`'s name: what a stale target
-- left behind by an edited body looks like.
run_meta do
  let tA : Lean.Name := `Cleap.Bridge.V5Emission.cpyA.T
  let tB : Lean.Name := `Cleap.Bridge.V5Emission.cpyB.T
  let eA : Lean.Name := `Cleap.Bridge.V5Emission.cpyA.toRef_eq
  let eB : Lean.Name := `Cleap.Bridge.V5Emission.cpyB.toRef_eq
  let ci ← Lean.getConstInfo tA
  let some v := ci.value? | throwError "no value"
  Lean.addDecl (Lean.Declaration.defnDecl
    { name := tB, levelParams := [], type := ci.type, value := v,
      hints := Lean.ReducibilityHints.regular 0, safety := Lean.DefinitionSafety.safe })
  Cleap.Meta.recordGenerated #[tB]
  let ei ← Lean.getConstInfo eA
  Lean.addDecl (Lean.Declaration.thmDecl
    { name := eB, levelParams := [], type := ei.type, value := Lean.mkConst eA })
  Cleap.Meta.recordGeneratedProofs #[eB]

/--
error: #logic_pairing: the shared target `Cleap.Bridge.V5Emission.cpyB.T` does not match the present declaration of `Cleap.Bridge.V5Emission.cpyB.L` (its body changed since the target was emitted): refused, not reused
-/
#guard_msgs in
#logic_pairing cpyB

/--
info: #logic_pairing? Cleap.Bridge.V5Emission.cpyB: the shared translation is refused, which blocks both halves:
#logic_pairing: the shared target `Cleap.Bridge.V5Emission.cpyB.T` does not match the present declaration of `Cleap.Bridge.V5Emission.cpyB.L` (its body changed since the target was emitted): refused, not reused
-/
#guard_msgs in
#logic_pairing? cpyB

/--
info: [(Cleap.Bridge.V5Emission.cpyB.snd, false), (Cleap.Bridge.V5Emission.cpyB.cmpF, false)]
-/
#guard_msgs in
run_meta do
  Lean.logInfo m!"{← present [`Cleap.Bridge.V5Emission.cpyB.snd,
    `Cleap.Bridge.V5Emission.cpyB.cmpF]}"

end Cleap.Bridge.V5Emission
