import Cleap.Bridge.V5Client
import Cleap.Bridge.V7Client
import Cleap.Bridge.E3CompanyV5
import Cleap.Bridge.E3CompanyV7
import Cleap.Std.Peano
import Cleap.Bridge.PairCase

/-!
# Cleap.Bridge.E4Tests: expected types of the clients' claims, and the evidence rule (step E4)

doc/TASK-E4.md H12, C10 and C7.

* **C10.** Each public claim of steps V5's and V7's fresh clients is stated here with an explicit
  type, and `#e4_expect` compares the declared type with the elaborated one **as expressions**
  (after instantiating metavariables), so neither definitional unfolding nor a change on both sides
  of the census comparison (`Cleap.Bridge.E3Census`) can hide a changed statement (Fable's ruling on
  E4, 9).
* **H12.** In one module, each client's public claims have the same type as their copies in the
  company modules (`E3CompanyV5`, `E3CompanyV7`), once the namespace is renamed back; private
  helpers such as matchers may differ.
* **C7.** The evidence policy reads the inventory (E4.4): a lemma in either of two library modules is
  library, so moving it between them can't change a claim's record (the record of `e12.sound`,
  pinned in `Cleap/Bridge/B4Tests.lean`, lists neither); an example module's lemma is evidence.
-/

namespace Cleap.Bridge.E4Tests

open Lean Elab Command

/-- `#e4_expect c : T`: the declared type of `c` is `T`, as an expression. -/
elab "#e4_expect " id:ident " : " t:term : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let ci ← getConstInfo n
  let T ← Term.elabType t
  Term.synthesizeSyntheticMVarsNoPostponing
  let T ← instantiateMVars T
  unless T == ci.type do
    throwError "E4 C10: the declared type of {n} is{indentExpr ci.type}\nnot the expected{indentExpr T}"

/-- Step V5's client's source, written out (a macro, so the comparison sees the term itself):
`let x := free; let y := 0; recNat x y (succ⁶ y)`. -/
local macro "sixFreeTerm" : term =>
  `((Cleap.Source.Tm.let_ .free (.let_ .nzero (.recNat (.var (.there .here)) (.var .here)
      (.succ (.succ (.succ (.succ (.succ (.succ (.var .here))))))))) : Cleap.Source.Tm [] .nat))

/-- Step V7's client's source: `let x := free; recNat x 0 (succ⁶ y)`. -/
local macro "sixQTerm" : term =>
  `((Cleap.Source.Tm.let_ .free (.recNat (.var .here) .nzero
      (.succ (.succ (.succ (.succ (.succ (.succ (.var .here)))))))) : Cleap.Source.Tm [] .nat))

open Cleap.Bridge.V5Client Cleap.Bridge.V7Client

#e4_expect sixFree.certified : Certified sixFree.ctx sixFree.L
#e4_expect sixFree.covered : Covered sixFree.ctx defaultSchedule sixFreeTerm scalarView sixFree.L
#e4_expect sixFree.sound : SourceSound sixFree.ctx sixFreeTerm scalarView sixFree.L
#e4_expect sixFree.correct : Correct sixFree.ctx defaultSchedule sixFreeTerm scalarView sixFree.L
#e4_expect sixFreeS.certified : Certified sixFreeS.ctx sixFreeS.L
#e4_expect sixFreeS.sound : SourceSound sixFreeS.ctx sixFreeTerm scalarView sixFreeS.L
#e4_expect sixQ.certified : Certified sixQ.ctx sixQ.L
#e4_expect sixQ.covered : Covered sixQ.ctx defaultSchedule sixQTerm scalarView sixQ.L
#e4_expect sixQ.sound : SourceSound sixQ.ctx sixQTerm scalarView sixQ.L
#e4_expect sixQ.correct : Correct sixQ.ctx defaultSchedule sixQTerm scalarView sixQ.L

/-! ## H12: a client and its company copy -/

/-- Renames the company namespace back to the client's in every constant of `e`. -/
def unCompany (client : Name) (e : Expr) : Expr :=
  let company := `Cleap.Bridge.E3Company ++ client.componentsRev.head!.toString.toName
  e.replace fun
    | .const n us =>
      if company.isPrefixOf n then
        some (.const (n.replacePrefix company client) us)
      else none
    | _ => none

/-- The public claims compared with their company copies. -/
def publicClaims : List (Name × Name) :=
  [(`Cleap.Bridge.V5Client, `sixFree.certified), (`Cleap.Bridge.V5Client, `sixFree.covered),
   (`Cleap.Bridge.V5Client, `sixFree.sound), (`Cleap.Bridge.V5Client, `sixFree.correct),
   (`Cleap.Bridge.V5Client, `sixFreeS.certified), (`Cleap.Bridge.V5Client, `sixFreeS.sound),
   (`Cleap.Bridge.V7Client, `sixQ.certified), (`Cleap.Bridge.V7Client, `sixQ.covered),
   (`Cleap.Bridge.V7Client, `sixQ.sound), (`Cleap.Bridge.V7Client, `sixQ.correct)]

/-- info: H12: 10 public claims have the same type in each client and its company copy -/
#guard_msgs in
run_meta do
  let env ← getEnv
  for (client, c) in publicClaims do
    let company := `Cleap.Bridge.E3Company ++ client.componentsRev.head!.toString.toName
    let some a := env.find? (client ++ c) | throwError "H12: {client ++ c} is not declared"
    let some b := env.find? (company ++ c) | throwError "H12: {company ++ c} is not declared"
    unless unCompany client b.type == a.type do
      throwError "H12: the copy {company ++ c} has another type than {client ++ c}"
  logInfo m!"H12: {publicClaims.length} public claims have the same type in each client and its company copy"

/-! ## C7: the evidence rule by inventory, not by path -/

/-- info: [true, true, false] -/
#guard_msgs in
run_meta do
  let env ← getEnv
  -- `toRef_hom` moved to `Cleap/Std/` in step E3; a lemma of the same kind stays in a bridge module.
  logInfo m!"{[Cleap.Meta.isLibrary env ``Cleap.Tests.Milestone.toRef_hom,
    Cleap.Meta.isLibrary env ``Cleap.Bridge.AtomPairedGen.toRef_choice2,
    Cleap.Meta.isLibrary env ``Cleap.Bridge.V5Client.sixFree.certified]}"

end Cleap.Bridge.E4Tests
