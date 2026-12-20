import Cleap.Bridge.AuditAll
import Cleap.Bridge.V10Tests
import Cleap.Bridge.V18KeyForge

/-!
# Cleap.Bridge.V18Tests: a validator guided by the emitted record (step V18)

doc/TASK-V18.md. The validator (`Cleap.Meta.PairGen.validateBody`, the pure half
`Cleap.Bridge.Regions.validate`, proved sound: E1) reads a unit's body before inlining and matches
each occurrence once against the lifter's record (R1).

* **T1**: R3's four refusals, by the validator alone: `mutTwo`, `mutConst`, a digit alias
  (`mutDigit`) and a swapped receiver (`mutSwap`, and a swapped callee `mutCallee`, here), each
  against the record of the shape it imitates; the intended bodies against their own records are
  accepted.
* **T2**: every supported lift in this environment, validator against the production checks, one
  pin per module (`#record_parallel M`); `#record_parallel_complete` fails on a module with records
  that has no pin here.
* **T3**: a stale record (its recorded hash is not the current body's): refused on consumption.
* **T4**: two modules that each write a record under one declaration name (`V18KeyBase`,
  `V18KeyForge`), imported together: refused, the modules named in a fixed order; a failure
  injected after the lifter's work leaves no key, and the retry writes one.
* **E2, T5**: the emitter's standalone lambdas, tied to the body on consumption and walked
  independently; a closure's captured datum apart from its supply.
* **T6**: V17's results, unchanged (restated here).
-/

namespace Cleap.Bridge.V18Tests

open Lean Meta Elab Command
open Cleap.Bridge.Regions
open Cleap.Meta.PairGen (Verdict validateBody validateDecl productionVerdict findRecordIn recordOfRun
  bodyDeclOf)
open Cleap.Bridge.V10Tests
open KicsLean (Supply)
open Cleap.Tests (N)

/-! ## T1: R3's four refusals, by the validator alone -/

/-- The record of unit `u`, from the lifter's records, by its key. -/
def recordOf (u : Name) : MetaM Record := do
  let D := bodyDeclOf (← getEnv) u
  match ← Cleap.Meta.PairGen.findRecord D with
  | .error v => throwError m!"no record for `{u}`: {repr v}"
  | .ok (k, rec) =>
    match recordOfRun k.unit rec with
    | .ok r => return r
    | .error m => throwError m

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

open KicsLean.NonDet in
/-- **A swapped callee**: `addTwo`'s level with its sub-supply `site 0 s` handed to `addC`'s lift,
not to the level itself. -/
def mutCallee.G (k : Supply → N.L → N.L → N.L) (lvl : Nat) (s : Supply) (y : N.L) (x : N.L) : N.L :=
  match x with
  | .zero => y
  | .succ x' =>
    have r := V7Tests.addC.L lvl (Cleap.Supply.site 0 s) y x'
    Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => r.succ) fun _ => r.succ.succ
  | .choice i ars alts => choice i ars fun j => mutCallee.G k lvl s y (alts j)
  | .fail => fail
  | .hole i => N.L.narrow i (k s y)
  | .guard g c x' => guard g c (mutCallee.G k lvl s y x')
  | .cut => cut

/-- The verdict on a body against the record of unit `u`. -/
def against (D : Name) (u : Name) : MetaM Verdict := do
  validateBody D (← recordOf u)

/--
info: [Cleap.Meta.PairGen.Verdict.accept,
 Cleap.Meta.PairGen.Verdict.accept,
 Cleap.Meta.PairGen.Verdict.accept,
 Cleap.Meta.PairGen.Verdict.accept]
-/
#guard_msgs in
#eval return [← against ``addTwo.G `Cleap.Bridge.V10Tests.addTwo,
  ← against ``V7Tests.addC.G `Cleap.Bridge.V7Tests.addC, ← against ``addD.G `Cleap.Bridge.V10Tests.addD,
  -- `addC` and `addTwo` have one history (V17's T5): the validator accepts either body against the
  -- other's record; only the key tells them apart (V18.3)
  ← against ``V7Tests.addC.G `Cleap.Bridge.V10Tests.addTwo]

-- **T1, `mutTwo`**: two occurrences at `site 0 s`, one in the record.
/--
info: Cleap.Meta.PairGen.Verdict.refuse
  "the occurrences of the unit's body do not match its record one to one: record [[0] the level, [1] allocation], body [[1] allocation, [0] the level, [0] the level]"
-/
#guard_msgs in #eval against ``mutTwo.G `Cleap.Bridge.V10Tests.addTwo

-- **T1, `mutConst`**: its uses are `addTwo`'s (V17: one history), but the recursive call is inside
-- a function value handed to `dup`, which may run it twice.
/--
info: Cleap.Meta.PairGen.Verdict.refuse
  "the use at [0] in the unit's body is inside a function value handed to `Cleap.Bridge.V10Tests.dup`, whose calls of it are not modelled"
-/
#guard_msgs in #eval against ``mutConst.G `Cleap.Bridge.V10Tests.addTwo

-- **T1, a digit alias**: `let j := 0; … site j s`.
/--
info: Cleap.Meta.PairGen.Verdict.refuse
  "the validator cannot read the body: a site whose digit is not a literal (a digit alias):\n  Cleap.Supply.site j s"
-/
#guard_msgs in #eval against ``mutDigit.G `Cleap.Bridge.V10Tests.addTwo

-- **T1, a swapped receiver**: the allocation and the recursive call at exchanged sites.
/--
info: Cleap.Meta.PairGen.Verdict.refuse
  "the occurrences of the unit's body do not match its record one to one: record [[0] the level, [1] allocation], body [[0] allocation, [1] the level]"
-/
#guard_msgs in #eval against ``mutSwap.G `Cleap.Bridge.V7Tests.addC

-- **T1, a swapped callee**: the sub-supply handed to another function than the record says.
/--
info: Cleap.Meta.PairGen.Verdict.refuse
  "the occurrences of the unit's body do not match its record one to one: record [[0] the level, [1] allocation], body [[0] `Cleap.Bridge.V7Tests.addC.L`, [1] allocation]"
-/
#guard_msgs in #eval against ``mutCallee.G `Cleap.Bridge.V10Tests.addTwo

-- The other mutants of V13 and V15, by the validator alone, against `addTwo`'s record.
/--
info: [Cleap.Meta.PairGen.Verdict.refuse
   "the occurrences of the unit's body do not match its record one to one: record [[0] the level, [1] allocation], body [[1] allocation, [0] the level, [0] the level]",
 Cleap.Meta.PairGen.Verdict.refuse
   "the use at [0] in the unit's body is inside a function value bound by `let g`, which may be applied more than once",
 Cleap.Meta.PairGen.Verdict.refuse
   "the use at [0] in the unit's body is inside a function value handed to `Cleap.Bridge.V10Tests.dup`, whose calls of it are not modelled",
 Cleap.Meta.PairGen.Verdict.refuse
   "the use at [0] in the unit's body is inside a function value handed to `Cleap.Bridge.V10Tests.dup`, whose calls of it are not modelled",
 Cleap.Meta.PairGen.Verdict.refuse
   "the use at [0] in the unit's body is inside a function value handed to `Cleap.Bridge.V10Tests.dup`, whose calls of it are not modelled"]
-/
#guard_msgs in
#eval return [← against ``mutAlias.G `Cleap.Bridge.V10Tests.addTwo,
  ← against ``mutClosure.G `Cleap.Bridge.V10Tests.addTwo,
  ← against ``mutHelper.G `Cleap.Bridge.V10Tests.addTwo,
  ← against ``mutHelperApp.G `Cleap.Bridge.V10Tests.addTwo,
  ← against ``mutWrap.G `Cleap.Bridge.V10Tests.addTwo]

/-! ## T2: every supported lift, validator against the production checks, per module -/

/-- What one module's records give: bodies read, and the lines of the disagreements. -/
structure ModuleReport where
  bodies : Nat := 0
  levels : Nat := 0
  accepted : Nat := 0
  refused : Nat := 0
  lines : Array String := #[]

/-- The verdict as a short phrase, with its reason. -/
def verdictLine : Verdict → String
  | .accept => "accepts"
  | .refuse why => s!"refuses ({why})"
  | .unavailable why => s!"has no record ({why})"

/-- **T2 for module `M`**: every body whose record module `M` wrote. For a level (`u.G`) both the
validator and the production checks (`recCallFault`, `sharedRecSupply`) run, and a disagreement,
or a validator without a record where production accepts, is listed with both verdicts (R2, R3).
For a body with no level the production checks do not apply; a validator refusal is listed. -/
def moduleReport (M : Name) : MetaM ModuleReport := do
  let st := Cleap.Meta.recordKeyExt.getState (← getEnv)
  let ds := (st.toList.filter fun (_, ks) => ks.any (·.module == M)).map (·.1)
  let ds := ds.toArray.qsort (·.toString < ·.toString)
  let mut r : ModuleReport := {}
  for D in ds do
    let v ← validateDecl D
    r := { r with bodies := r.bodies + 1 }
    match v with
    | .accept => r := { r with accepted := r.accepted + 1 }
    | .refuse _ => r := { r with refused := r.refused + 1 }
    | .unavailable _ => pure ()
    if D.getString! == "G" then
      r := { r with levels := r.levels + 1 }
      let p ← productionVerdict D
      let gap := match v, p with
        | .unavailable _, .accept => true
        | _, _ => v.disagrees p
      if gap then
        r := { r with lines := r.lines.push s!"{D}: the validator {verdictLine v}; production {verdictLine p}" }
    else if let .refuse why := v then
      r := { r with lines := r.lines.push s!"{D} (no level): the validator refuses ({why})" }
  return r

/-- The marker that module `M` has a pin here. -/
def coveredName (M : Name) : Name := `Cleap.Bridge.V18Tests.covered ++ M

/-- **T2, one module's pin**: prints the module's report and marks it covered. -/
elab "#record_parallel " m:ident : command => do
  let M := m.getId
  liftTermElabM do
    let r ← moduleReport M
    let head := s!"{M}: {r.bodies} bodies with records, {r.levels} levels, the validator accepts {r.accepted}, refuses {r.refused}, has no record for {r.bodies - r.accepted - r.refused}"
    logInfo (String.intercalate "\n" (head :: r.lines.toList))
    addDecl (.defnDecl (← mkDefinitionValInferringUnsafe (coveredName M) [] (mkConst ``Unit)
      (mkConst ``Unit.unit) .abbrev))

/-- **T2, completeness**: every module that wrote a record in this environment has a pin here. -/
elab "#record_parallel_complete" : command => liftTermElabM do
  let st := Cleap.Meta.recordKeyExt.getState (← getEnv)
  let mods := st.toList.foldl (fun acc (_, ks) => ks.foldl (fun acc k => acc.insert k.module) acc) NameSet.empty
  let env ← getEnv
  let missing := mods.toList.filter fun M => !env.contains (coveredName M)
  unless missing.isEmpty do
    throwError m!"modules with records and no pin of T2 here: {missing}"
  logInfo m!"every module with records has a pin of T2 here"

/-! ### The pins, one per module (T2)

Each pin: the module, how many bodies it wrote records for, how many are levels (where the
production checks apply), how many the validator accepts, refuses, and finds no record for (the
lifter wrote a key but emitted no summary, step V16.3); then every disagreement with both
verdicts, every level where production accepts and the validator has no record, and every body
without a level that the validator refuses. -/

/-- info: Cleap.Bridge.AtomPaired: 2 bodies with records, 0 levels, the validator accepts 2, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.AtomPaired

/-- info: Cleap.Bridge.AtomPairedGen: 3 bodies with records, 0 levels, the validator accepts 3, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.AtomPairedGen

/-- info: Cleap.Bridge.B4Tests: 4 bodies with records, 0 levels, the validator accepts 4, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.B4Tests

/-- info: Cleap.Bridge.B5Tests: 3 bodies with records, 0 levels, the validator accepts 3, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.B5Tests

/-- info: Cleap.Bridge.B6ConflictBase: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.B6ConflictBase

/-- info: Cleap.Bridge.B6Tests: 7 bodies with records, 0 levels, the validator accepts 7, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.B6Tests

/-- info: Cleap.Bridge.B6View: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.B6View

/-- info: Cleap.Bridge.B7Base: 2 bodies with records, 0 levels, the validator accepts 2, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.B7Base

/-- info: Cleap.Bridge.CallReading: 7 bodies with records, 0 levels, the validator accepts 5, refuses 0, has no record for 2 -/
#guard_msgs in
#record_parallel Cleap.Bridge.CallReading

/-- info: Cleap.Bridge.CapabilityRecordTests: 1 bodies with records, 0 levels, the validator accepts 0, refuses 0, has no record for 1 -/
#guard_msgs in
#record_parallel Cleap.Bridge.CapabilityRecordTests

/-- info: Cleap.Bridge.CaseRecTests: 3 bodies with records, 0 levels, the validator accepts 3, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.CaseRecTests

/-- info: Cleap.Bridge.CheckedPaired: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.CheckedPaired

/-- info: Cleap.Bridge.ClaimsTests: 2 bodies with records, 0 levels, the validator accepts 2, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.ClaimsTests

/-- info: Cleap.Bridge.E3CompanyV5: 2 bodies with records, 0 levels, the validator accepts 2, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.E3CompanyV5

/-- info: Cleap.Bridge.E3CompanyV7: 3 bodies with records, 0 levels, the validator accepts 3, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.E3CompanyV7

/-- info: Cleap.Bridge.E5Registration: 9 bodies with records, 1 levels, the validator accepts 9, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.E5Registration

/-- info: Cleap.Bridge.ExtractRecTests: 7 bodies with records, 1 levels, the validator accepts 7, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.ExtractRecTests

/-- info: Cleap.Bridge.ExtractTests: 8 bodies with records, 0 levels, the validator accepts 8, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.ExtractTests

/-- info: Cleap.Bridge.FirstPage: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.FirstPage

/-- info: Cleap.Bridge.G1Mutant: 2 bodies with records, 0 levels, the validator accepts 2, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.G1Mutant

/-- info: Cleap.Bridge.G1Query: 3 bodies with records, 0 levels, the validator accepts 3, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.G1Query

/-- info: Cleap.Bridge.G2Query: 5 bodies with records, 0 levels, the validator accepts 5, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.G2Query

/-- info: Cleap.Bridge.G3Query: 9 bodies with records, 0 levels, the validator accepts 9, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.G3Query

/-- info: Cleap.Bridge.G4Query: 3 bodies with records, 0 levels, the validator accepts 3, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.G4Query

/-- info: Cleap.Bridge.G4Tutorial: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.G4Tutorial

/-- info: Cleap.Bridge.G5Pair: 2 bodies with records, 0 levels, the validator accepts 2, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.G5Pair

/-- info: Cleap.Bridge.G5Query: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.G5Query

/-- info: Cleap.Bridge.G6Mixed: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.G6Mixed

/-- info: Cleap.Bridge.G6OrderA: 3 bodies with records, 0 levels, the validator accepts 3, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.G6OrderA

/-- info: Cleap.Bridge.G6OrderB: 3 bodies with records, 0 levels, the validator accepts 3, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.G6OrderB

/-- info: Cleap.Bridge.G6T2: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.G6T2

/-- info: Cleap.Bridge.G6Tests: 2 bodies with records, 0 levels, the validator accepts 2, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.G6Tests

/-- info: Cleap.Bridge.G7Client: 5 bodies with records, 0 levels, the validator accepts 5, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.G7Client

/-- info: Cleap.Bridge.G7Tests: 10 bodies with records, 0 levels, the validator accepts 10, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.G7Tests

/-- info: Cleap.Bridge.GuardSupp: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.GuardSupp

/-- info: Cleap.Bridge.KxChoice: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.KxChoice

/-- info: Cleap.Bridge.LetFuelCall: 7 bodies with records, 0 levels, the validator accepts 7, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.LetFuelCall

/-- info: Cleap.Bridge.M1Client: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.M1Client

/-- info: Cleap.Bridge.M1Tests: 6 bodies with records, 0 levels, the validator accepts 6, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.M1Tests

/-- info: Cleap.Bridge.NEG4Tests: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.NEG4Tests

/-- info: Cleap.Bridge.OpenPaired: 4 bodies with records, 0 levels, the validator accepts 3, refuses 0, has no record for 1 -/
#guard_msgs in
#record_parallel Cleap.Bridge.OpenPaired

/-- info: Cleap.Bridge.P10Tests: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.P10Tests

/-- info: Cleap.Bridge.P11Alias: 3 bodies with records, 0 levels, the validator accepts 3, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.P11Alias

/-- info: Cleap.Bridge.P11Client: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.P11Client

/-- info: Cleap.Bridge.P11Mutants: 2 bodies with records, 0 levels, the validator accepts 2, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.P11Mutants

/-- info: Cleap.Bridge.P11Query: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.P11Query

/-- info: Cleap.Bridge.P11Surface: 7 bodies with records, 0 levels, the validator accepts 7, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.P11Surface

/-- info: Cleap.Bridge.P12Tests: 11 bodies with records, 0 levels, the validator accepts 9, refuses 0, has no record for 2 -/
#guard_msgs in
#record_parallel Cleap.Bridge.P12Tests

/-- info: Cleap.Bridge.P15Tests: 2 bodies with records, 0 levels, the validator accepts 2, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.P15Tests

/-- info: Cleap.Bridge.P16Tests: 2 bodies with records, 1 levels, the validator accepts 2, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.P16Tests

/-- info: Cleap.Bridge.PairEnvGenTests: 3 bodies with records, 0 levels, the validator accepts 3, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.PairEnvGenTests

/-- info: Cleap.Bridge.PairEnvGuardTests: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.PairEnvGuardTests

/-- info: Cleap.Bridge.PairGenTests: 13 bodies with records, 0 levels, the validator accepts 13, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.PairGenTests

/-- info: Cleap.Bridge.PairIterates: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.PairIterates

/-- info: Cleap.Bridge.PairRecGen: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.PairRecGen

/-- info: Cleap.Bridge.PairSourceGen: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.PairSourceGen

/-- info: Cleap.Bridge.PairSourceNest: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.PairSourceNest

/-- info: Cleap.Bridge.PairTypingTests: 3 bodies with records, 0 levels, the validator accepts 3, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.PairTypingTests

/-- info: Cleap.Bridge.PairUnifyGen: 2 bodies with records, 0 levels, the validator accepts 2, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.PairUnifyGen

/-- info: Cleap.Bridge.R1Tests: 5 bodies with records, 0 levels, the validator accepts 5, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.R1Tests

/-- info: Cleap.Bridge.R2Tests: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.R2Tests

/-- info: Cleap.Bridge.ReadingDiagnosticsTests: 5 bodies with records, 0 levels, the validator accepts 3, refuses 0, has no record for 2 -/
#guard_msgs in
#record_parallel Cleap.Bridge.ReadingDiagnosticsTests

/-- info: Cleap.Bridge.ReadingTests: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.ReadingTests

/-- info: Cleap.Bridge.S10Surface: 3 bodies with records, 1 levels, the validator accepts 3, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.S10Surface

/-- info: Cleap.Bridge.S5Call5: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.S5Call5

/-- info: Cleap.Bridge.S5Guard: 2 bodies with records, 0 levels, the validator accepts 2, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.S5Guard

/-- info: Cleap.Bridge.SumChoice: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.SumChoice

/-- info: Cleap.Bridge.SumToOpen: 4 bodies with records, 0 levels, the validator accepts 4, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.SumToOpen

/-- info: Cleap.Bridge.T6Joint: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.T6Joint

/-- info: Cleap.Bridge.Target: 3 bodies with records, 0 levels, the validator accepts 3, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.Target

/-- info: Cleap.Bridge.U1Tests: 5 bodies with records, 0 levels, the validator accepts 5, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.U1Tests

/-- info: Cleap.Bridge.U2Tests: 12 bodies with records, 0 levels, the validator accepts 12, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.U2Tests

/--
info: Cleap.Bridge.V10Tests: 12 bodies with records, 4 levels, the validator accepts 11, refuses 0, has no record for 1
Cleap.Bridge.V10Tests.lamRec.G: the validator accepts; production refuses (#logic_pairing: `Cleap.Bridge.V10Tests.lamRec.G` has a function containing a recursive call handed to `Cleap.Bridge.V10Tests.twiceF.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `Cleap.Bridge.V10Tests.lamRec.G.eq_def` would stand for several calls; refused (step V13 G3))
-/
#guard_msgs in
#record_parallel Cleap.Bridge.V10Tests

/-- info: Cleap.Bridge.V11Tests: 2 bodies with records, 0 levels, the validator accepts 2, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.V11Tests

/-- info: Cleap.Bridge.V14Tests: 10 bodies with records, 0 levels, the validator accepts 10, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.V14Tests

/--
info: Cleap.Bridge.V18KeyBase: 1 bodies with records, 1 levels, the validator accepts 0, refuses 1, has no record for 0
Cleap.Bridge.V18KeyBase.keyed.G: the validator refuses (`Cleap.Bridge.V18KeyBase.keyed.G` has 2 records, written by [Cleap.Bridge.V18KeyBase, Cleap.Bridge.V18KeyForge]: no record is chosen by import order, so all are refused); production accepts
-/
#guard_msgs in
#record_parallel Cleap.Bridge.V18KeyBase

/--
info: Cleap.Bridge.V18KeyForge: 1 bodies with records, 1 levels, the validator accepts 0, refuses 1, has no record for 0
Cleap.Bridge.V18KeyBase.keyed.G: the validator refuses (`Cleap.Bridge.V18KeyBase.keyed.G` has 2 records, written by [Cleap.Bridge.V18KeyBase, Cleap.Bridge.V18KeyForge]: no record is chosen by import order, so all are refused); production accepts
-/
#guard_msgs in
#record_parallel Cleap.Bridge.V18KeyForge

/-- info: Cleap.Bridge.V2Regressions: 4 bodies with records, 0 levels, the validator accepts 4, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.V2Regressions

/-- info: Cleap.Bridge.V5Client: 2 bodies with records, 0 levels, the validator accepts 2, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.V5Client

/-- info: Cleap.Bridge.V5Emission: 4 bodies with records, 0 levels, the validator accepts 4, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.V5Emission

/-- info: Cleap.Bridge.V7Client: 3 bodies with records, 0 levels, the validator accepts 3, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.V7Client

/-- info: Cleap.Bridge.V7Tests: 6 bodies with records, 1 levels, the validator accepts 6, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Bridge.V7Tests

/--
info: Cleap.Tests.Admissible: 10 bodies with records, 1 levels, the validator accepts 8, refuses 1, has no record for 1
Cleap.Tests.Admissible.apps.G: the validator has no record (`Cleap.Tests.Admissible.apps` hands the site [0] to a function value with no name here (a let-bound function, a function a call returns, a choice between functions): its callee is unknown, so no summary is emitted (step V16.3)); production accepts
Cleap.Tests.Admissible.queryChoice.L (no level): the validator refuses (the use at [0] in the unit's body is inside a function value handed to `List.L.cons`, whose calls of it are not modelled)
-/
#guard_msgs in
#record_parallel Cleap.Tests.Admissible

/-- info: Cleap.Tests.AltBound: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.AltBound

/-- info: Cleap.Tests.AtomSurface: 18 bodies with records, 0 levels, the validator accepts 18, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.AtomSurface

/-- info: Cleap.Tests.Boundaries: 17 bodies with records, 0 levels, the validator accepts 7, refuses 0, has no record for 10 -/
#guard_msgs in
#record_parallel Cleap.Tests.Boundaries

/-- info: Cleap.Tests.Capability: 6 bodies with records, 0 levels, the validator accepts 4, refuses 0, has no record for 2 -/
#guard_msgs in
#record_parallel Cleap.Tests.Capability

/-- info: Cleap.Tests.Capsule: 2 bodies with records, 1 levels, the validator accepts 2, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.Capsule

/-- info: Cleap.Tests.CapsuleCount: 6 bodies with records, 1 levels, the validator accepts 6, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.CapsuleCount

/-- info: Cleap.Tests.Combinations: 12 bodies with records, 0 levels, the validator accepts 9, refuses 0, has no record for 3 -/
#guard_msgs in
#record_parallel Cleap.Tests.Combinations

/-- info: Cleap.Tests.Constrained: 2 bodies with records, 0 levels, the validator accepts 2, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.Constrained

/-- info: Cleap.Tests.Constraints: 5 bodies with records, 0 levels, the validator accepts 5, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.Constraints

/-- info: Cleap.Tests.EmptyLog: 2 bodies with records, 0 levels, the validator accepts 2, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.EmptyLog

/-- info: Cleap.Tests.Evidence: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.Evidence

/-- info: Cleap.Tests.ExactStore: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.ExactStore

/-- info: Cleap.Tests.Exhibits: 4 bodies with records, 0 levels, the validator accepts 4, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.Exhibits

/-- info: Cleap.Tests.Fairness: 4 bodies with records, 0 levels, the validator accepts 4, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.Fairness

/-- info: Cleap.Tests.Grounding: 4 bodies with records, 0 levels, the validator accepts 4, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.Grounding

/-- info: Cleap.Tests.Milestone: 2 bodies with records, 0 levels, the validator accepts 2, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.Milestone

/-- info: Cleap.Tests.Names: 2 bodies with records, 0 levels, the validator accepts 2, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.Names

/-- info: Cleap.Tests.NamesDefs: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.NamesDefs

/-- info: Cleap.Tests.OpenAnswer: 3 bodies with records, 0 levels, the validator accepts 3, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.OpenAnswer

/-- info: Cleap.Tests.Operators: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.Operators

/-- info: Cleap.Tests.Precondition: 14 bodies with records, 0 levels, the validator accepts 14, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.Precondition

/-- info: Cleap.Tests.Q16: 3 bodies with records, 1 levels, the validator accepts 3, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.Q16

/--
info: Cleap.Tests.RegressCore: 5 bodies with records, 4 levels, the validator accepts 3, refuses 0, has no record for 2
List.filter.G: the validator accepts; production refuses (#logic_pairing: `List.filter.G` has a function containing a recursive call handed to `@List.filter.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `List.filter.G.eq_def` would stand for several calls; refused (step V13 G3))
List.foldl.G: the validator has no record (`List.foldl` hands the site [1] to a function value with no name here (a let-bound function, a function a call returns, a choice between functions): its callee is unknown, so no summary is emitted (step V16.3)); production accepts
-/
#guard_msgs in
#record_parallel Cleap.Tests.RegressCore

/--
info: Cleap.Tests.RegressFuns: 5 bodies with records, 2 levels, the validator accepts 4, refuses 0, has no record for 1
Cleap.Tests.RegressFuns.foldl.G: the validator has no record (`Cleap.Tests.RegressFuns.foldl` hands the site [1] to a function value with no name here (a let-bound function, a function a call returns, a choice between functions): its callee is unknown, so no summary is emitted (step V16.3)); production accepts
-/
#guard_msgs in
#record_parallel Cleap.Tests.RegressFuns

/-- info: Cleap.Tests.Review: 13 bodies with records, 3 levels, the validator accepts 6, refuses 1, has no record for 6 -/
#guard_msgs in
#record_parallel Cleap.Tests.Review

/-- info: Cleap.Tests.Rigid: 9 bodies with records, 0 levels, the validator accepts 7, refuses 0, has no record for 2 -/
#guard_msgs in
#record_parallel Cleap.Tests.Rigid

/-- info: Cleap.Tests.RigidInstances: 6 bodies with records, 0 levels, the validator accepts 6, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.RigidInstances

/-- info: Cleap.Tests.RunGenerated: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.RunGenerated

/-- info: Cleap.Tests.S5Evidence: 4 bodies with records, 0 levels, the validator accepts 4, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.S5Evidence

/-- info: Cleap.Tests.S5Keys: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.S5Keys

/-- info: Cleap.Tests.S5Legal: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.S5Legal

/-- info: Cleap.Tests.SearchDiff: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.SearchDiff

/-- info: Cleap.Tests.Shapes: 6 bodies with records, 4 levels, the validator accepts 4, refuses 2, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.Shapes

/-- info: Cleap.Tests.Sharing: 17 bodies with records, 1 levels, the validator accepts 8, refuses 0, has no record for 9 -/
#guard_msgs in
#record_parallel Cleap.Tests.Sharing

/-- info: Cleap.Tests.SortedAnswers: 4 bodies with records, 0 levels, the validator accepts 4, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.SortedAnswers

/-- info: Cleap.Tests.SumTo: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.SumTo

/-- info: Cleap.Tests.Surface: 1 bodies with records, 0 levels, the validator accepts 1, refuses 0, has no record for 0 -/
#guard_msgs in
#record_parallel Cleap.Tests.Surface

/-! ### Completeness (T2) -/

/-- info: every module with records has a pin of T2 here -/
#guard_msgs in
#record_parallel_complete

/-! ## T3: a stale record -/

/-- The key of `addTwo`'s record with another hash: the record of a body that has since changed. -/
def staleKey : MetaM Cleap.Meta.RecordKey := do
  let some ks := (Cleap.Meta.recordKeyExt.getState (← getEnv)).find? ``addTwo.G | throwError "no key"
  let some k := ks[0]? | throwError "no key"
  return { k with hash := k.hash + 1 }

/-- The verdict of a lookup, for pins. -/
def lookupText (r : Except Verdict (Cleap.Meta.RecordKey × Cleap.Meta.LiftSummary)) : String :=
  match r with
  | .ok (k, _) => s!"found the record of `{k.unit}`"
  | .error v => verdictLine v

/-- info: "found the record of `Cleap.Bridge.V10Tests.addTwo`" -/
#guard_msgs in
#eval return lookupText (← Cleap.Meta.PairGen.findRecord ``addTwo.G)

-- **T3**: the same key with the hash of another body is refused on consumption.
/-- info: "refuses (the record of `Cleap.Bridge.V10Tests.addTwo.G` (written by `Cleap.Bridge.V10Tests`) is stale: it was made for a body with hash 1753251902, and the declaration's body now has hash 1753251901)" -/
#guard_msgs in
#eval return lookupText (← findRecordIn ``addTwo.G #[← staleKey])

/-! ## T4: two modules, one declaration name; a failure injected after emission -/

-- **T4**: `V18KeyBase` (the lifter) and `V18KeyForge` each wrote a key under `keyed.G`.
/-- info: "refuses (`Cleap.Bridge.V18KeyBase.keyed.G` has 2 records, written by [Cleap.Bridge.V18KeyBase, Cleap.Bridge.V18KeyForge]: no record is chosen by import order, so all are refused)" -/
#guard_msgs in
#eval return verdictLine (← validateDecl ``Cleap.Bridge.V18KeyBase.keyed.G)

-- **T4, rollback**: a kernel failure injected after the lifter's work leaves no declaration and no
-- key; the retry under the same names (a dry run, so this module adds no lift of its own) succeeds.
/-- info: rollback: command `Cleap.Meta.elabLogicDef`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 52 declarations -/
#guard_msgs in
#e8_rollback command Cleap.Meta.elabLogicDef in
@[logic] def v18roll : N → N → N
  | .zero, y => y
  | .succ x, y => N.succ (v18roll x y) <|> y

-- **T4, one key per lift**: the lifter of `keyed` wrote exactly one key (the second is the forge's).
#guard_msgs in
#eval return ((((Cleap.Meta.recordKeyExt.getState (← getEnv)).find? ``Cleap.Bridge.V18KeyBase.keyed.G).getD #[]).filter
  (·.module == `Cleap.Bridge.V18KeyBase)).size

/-! ## V18.4: standalone lambdas from the emitter (E2, T5) -/

/-- The supply's position among a standalone lambda's parameters. -/
def supplyIdx (n : Name) : MetaM Nat := do
  forallTelescope (← getConstInfo n).type fun xs _ => do
    let some i ← xs.findIdxM? fun x => return (← inferType x).isConstOf ``KicsLean.Supply | return 0
    return i

open Cleap.Meta.PairGen (lamTie) in
-- **E2, the tie on consumption**: each emitted standalone lambda of V16's and V17's fixtures is,
-- syntactically, the lambda read again from the unit's current body.
/-- info: [true, true, true, true, true] -/
#guard_msgs in
#eval return [← lamTie `Cleap.Bridge.V10Tests.useTwice 0, ← lamTie `Cleap.Bridge.V10Tests.usePartial 0,
  ← lamTie `Cleap.Bridge.V10Tests.lamRec 0, ← lamTie `Cleap.Bridge.V10Tests.lamCoins 0,
  ← lamTie `Cleap.Bridge.V10Tests.useShared 0]

-- **E2, walked independently**: the walker reads each emitted standalone lambda as a definition of
-- its own and finds the record's history (V17's link, now without hand-written copies).
/-- info: [true, true, true, true, true] -/
#guard_msgs in
#eval return [← emittedHistory useTwice.lam0.summary ``useTwice.lam0.fn (← supplyIdx ``useTwice.lam0.fn) none,
  ← emittedHistory usePartial.lam0.summary ``usePartial.lam0.fn (← supplyIdx ``usePartial.lam0.fn) none,
  ← emittedHistory lamRec.lam0.summary ``lamRec.lam0.fn (← supplyIdx ``lamRec.lam0.fn) none,
  ← emittedHistory lamCoins.lam0.summary ``lamCoins.lam0.fn (← supplyIdx ``lamCoins.lam0.fn) none,
  ← emittedHistory useShared.lam0.summary ``useShared.lam0.fn (← supplyIdx ``useShared.lam0.fn) none]

-- **E2, against V17's hand-written copies**: the emitted lambdas are V17's copies, up to binder names.
/-- info: [true, true, true, true] -/
#guard_msgs in
#eval return [((← getConstInfo ``useTwice.lam0.fn).value!.eqv (← getConstInfo ``useTwiceLam).value!),
  ((← getConstInfo ``usePartial.lam0.fn).value!.eqv (← getConstInfo ``usePartialLam).value!),
  ((← getConstInfo ``lamRec.lam0.fn).value!.eqv (← getConstInfo ``lamRecLam).value!),
  ((← getConstInfo ``lamCoins.lam0.fn).value!.eqv (← getConstInfo ``lamCoinsLam).value!)]

-- **T5, captured data apart from captured supply (R8)**: `useShared`'s lambda takes the captured
-- `c` as a parameter (one datum, bound once outside the lambda) and a supply of its own.
/-- info: Cleap.Bridge.V10Tests.useShared.lam0.fn : Nat → (c : N.L) → (s : Supply) → (y : N.L) → N.L -/
#guard_msgs in
#check useShared.lam0.fn

/-- `useShared`'s lambda as a validated summary. -/
def useSharedLamV : VSum := ⟨useShared.lam0.summary, .raw (by decide)⟩

/-- **T5, two supplies**: bound by its recorded mode, the lambda applied twice by `twiceF` gets two
regions (a rebased supply per call: two delegations to `λf`, at `[0]` and `[1]`); the captured choice stays in the unit's record, once (V17's `v17_t3_record`). -/
theorem v18_t5 :
    (instantiateByMode [("f", useShared.lam0.supply, useSharedLamV)] ⟨[], []⟩ twiceF.summary).toOption =
      some [⟨[0], [0], .delegate (.fn "λf")⟩, ⟨[1], [1], .delegate (.fn "λf")⟩] ∧
    (useShared.summary.filter (·.kind == .alloc)).length = 1 := by
  decide

/-! ## T6: V17's results, unchanged -/

/-- V17's nested relabelling counterexample, restated. -/
example : sameUses twiceInst twiceFlat = true ∧ ¬ SameHistory twiceInst [] twiceFlat [] := v17_t5_nested

/-- V17's flat converse, restated. -/
example {a b : Summary} (ha : Flat a) (hb : Flat b) (h : sameUses a b = true) : SameHistory a [] b [] :=
  sameHistory_of_sameUses ha hb h

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.Regions.validate_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms validate_sound
/-- info: 'Cleap.Bridge.V18Tests.v18_t5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms v18_t5

end Cleap.Bridge.V18Tests
