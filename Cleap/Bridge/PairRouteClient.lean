import Cleap.Meta.PairGen

/-!
# Cleap.Bridge.PairRouteClient: the framework without the examples (step V5.1, test I2)

doc/TASK-V5.md I2; Fable's ruling on V5.1. This module imports only the framework: the route
(`Cleap.Bridge.PairRoute`), the generator's rules (`Cleap.Bridge.PairGenRules`) and the generator
(`Cleap.Meta.PairGen`). It checks that the route lemmas are in scope, that no module defining a
query of a record is imported and no such query resolves, and it pins, as a ratchet, the modules of
the closure that define a closed `@[logic]` declaration (fixture queries of the test tree under the
pairing theory: REPORT-V5's layering finding) and the number of registrations in scope; since step
E3 both are zero, and the closure, pinned too, holds no module of the test tree (doc/TASK-E3.md C1,
C2).
-/

namespace Cleap.Bridge.PairRouteClient

open Lean

/-! ## The route lemmas and G1 resolve -/

example := @Cleap.Bridge.PairRoute.covered_of_cmpF
example := @Cleap.Bridge.PairRoute.CmpF.choice
example := @Cleap.Bridge.PairRoute.CmpF.atom
example := @Cleap.Bridge.PairRoute.Cmp.letVar
example := @Cleap.Bridge.PairRoute.sourceSound_of_snd

/-! ## No module of a record's query, and none of its queries -/

run_meta do
  let env ← getEnv
  for m in [`Cleap.Bridge.LetFuelCall, `Cleap.Bridge.S5Call5, `Cleap.Bridge.S5Guard,
      `Cleap.Tests.S5Evidence, `Cleap.Bridge.T6Run, `Cleap.Bridge.B4Tests, `Cleap.Bridge.CallReading,
      `Cleap.Bridge.PairGenReg, `Cleap.Bridge.PairGenTests, `Cleap.Bridge.ClaimsTests,
      -- Step E3: the example modules the pairing theory imported before (REPORT-V5 F1).
      `Cleap.Bridge.AtomPaired, `Cleap.Bridge.AtomPairedGen, `Cleap.Bridge.CheckedPaired,
      `Cleap.Bridge.OpenPaired, `Cleap.Bridge.PairRecGen, `Cleap.Bridge.V2Regressions,
      `Cleap.Bridge.PairCheckedEx] do
    if env.header.moduleNames.contains m then throwError "I2: the framework imports {m}"
  for q in [`Cleap.Bridge.LetFuelCall.call5, `Cleap.Bridge.S5Guard.call6,
      `Cleap.Bridge.S5Guard.call6U, `Cleap.Tests.S5Evidence.predQ,
      `Cleap.Bridge.PairGenTests.caseRec, `Cleap.Bridge.S5Call5.call5M] do
    if env.contains (q ++ `L) then throwError "I2: the query {q} is in scope"

/-! ## The ratchet: closed `@[logic]` declarations under the framework, and registrations -/

/-- The modules of the closure that define a closed (parameterless) `@[logic]` declaration, and
the number of registrations in scope. Step E3 brought both to zero (test C1). -/
def debt : MetaM (List Name × Nat) := do
  let env ← getEnv
  let funs := (Cleap.Meta.liftedFunExt.getState env).toList
  let mut mods : NameSet := {}
  for (_, info) in funs do
    if info.groupArity == 0 then
      if let some i := env.getModuleIdxFor? info.lift then
        mods := mods.insert env.header.moduleNames[i.toNat]!
  let regs := (Cleap.Meta.registrationExt.getState env).size
  return (mods.toList.mergeSort (·.toString < ·.toString), regs)

/--
info: ([], 0)
-/
#guard_msgs in
run_meta do logInfo m!"{← debt}"

-- C1 as an assertion: the ratchet stays at zero.
run_meta do
  let (mods, regs) ← debt
  unless mods.isEmpty && regs == 0 do
    throwError "E3 C1: the generator's closure defines closed queries in {mods}, {regs} registrations"

/-! ## The closure (step E3.0)

doc/TASK-E3.md E3.0, C2. The modules of the package that the generator's closure holds, pinned
(150 when step E3 started, with 13 of the test tree; REPORT-E3 lists them; 134 since step S9 added
`KicsLean.Prepare`; step C5 added `KicsLean.CountDerivations`, which `KicsLean.CapsuleCount` imports; step I22 took out
`KicsLean.SortCounterexample`, an example since then).
Any new entry is a
change this pin shows. -/

/-- The modules of the package (`Cleap`, `KicsLean`) imported, sorted. -/
def closure : MetaM (List Name) := do
  let env ← getEnv
  let mods := env.header.moduleNames.toList.filter fun m =>
    (`Cleap).isPrefixOf m || (`KicsLean).isPrefixOf m
  return mods.mergeSort (·.toString < ·.toString)

/-- The modules of the test tree in the closure (test C2). -/
def testTree : MetaM (List Name) := do
  return (← closure).filter fun m => (`Cleap.Tests).isPrefixOf m || m == `KicsLean.Tests

/--
info: 160
-/
#guard_msgs in
run_meta do logInfo m!"{(← closure).length}"

/-- info: [] -/
#guard_msgs in
run_meta do logInfo m!"{← testTree}"

-- C2 and, since step E4.5, C9 as an assertion: no module under `Cleap/Tests/` and not
-- `KicsLean.Tests`. Until E4.5 `KicsLean.Tests` stayed, through
-- `KicsLean.OpenAnswer → KicsLean.ReferenceMilestone → KicsLean.GoodPrograms` (REPORT-E3 F8);
-- the numeral now lives in the runtime module `KicsLean.Numerals`.
run_meta do
  let t ← testTree
  unless t.isEmpty do throwError "E4 C9: the generator's closure holds the test modules {t}"

/-! ## The ratchet on the inventory (step E4, Fable's ruling 1)

Every module of the package in the generator's closure states a library category (since step I9 read
from each module's own fact, `Cleap.Meta.Inventory.librarySetOf`; `lake exe audit` checks the facts
against the list in `Audit/Library.lean`), with no exception since step E4.5 removed the one excepted edge of H13
(`KicsLean.OpenAnswer → KicsLean.ReferenceMilestone`). -/

/-- The modules of the closure that are not library modules of the inventory. -/
def notLibrary : MetaM (List Name) := do
  let lib := Cleap.Meta.Inventory.librarySetOf (← getEnv)
  return (← closure).filter (!lib.contains ·)

/-- info: [] -/
#guard_msgs in
run_meta do logInfo m!"{← notLibrary}"

run_meta do
  let extra ← notLibrary
  unless extra.isEmpty do
    throwError "E4: the generator's closure holds modules outside the library list: {extra}"

/--
info: [Cleap.Bridge.A6Refine,
 Cleap.Bridge.A7Case,
 Cleap.Bridge.A7Rules,
 Cleap.Bridge.A8RecTwo,
 Cleap.Bridge.A8Unused,
 Cleap.Bridge.CaseRec,
 Cleap.Bridge.CaseRecIndexed,
 Cleap.Bridge.CheckedOp,
 Cleap.Bridge.CoverJoint,
 Cleap.Bridge.DetBind,
 Cleap.Bridge.Encoding,
 Cleap.Bridge.Extract,
 Cleap.Bridge.Faithful,
 Cleap.Bridge.GraphRead,
 Cleap.Bridge.NoAtomRules,
 Cleap.Bridge.PVal,
 Cleap.Bridge.PairCase,
 Cleap.Bridge.PairChecked,
 Cleap.Bridge.PairComplete,
 Cleap.Bridge.PairCompleteF,
 Cleap.Bridge.PairGenRules,
 Cleap.Bridge.PairLetF,
 Cleap.Bridge.PairRec,
 Cleap.Bridge.PairRecRules,
 Cleap.Bridge.PairRoute,
 Cleap.Bridge.PairRouteAt,
 Cleap.Bridge.PairSound,
 Cleap.Bridge.PathRun,
 Cleap.Bridge.RecLSLift,
 Cleap.Bridge.RecSupply,
 Cleap.Bridge.Regions,
 Cleap.Bridge.StableIdentity,
 Cleap.Bridge.Statement,
 Cleap.Category,
 Cleap.Meta.Admissible,
 Cleap.Meta.Alts,
 Cleap.Meta.Atomic,
 Cleap.Meta.Audit,
 Cleap.Meta.Body,
 Cleap.Meta.Capability,
 Cleap.Meta.CaseTree,
 Cleap.Meta.ChoiceScope,
 Cleap.Meta.Connect,
 Cleap.Meta.Evidence,
 Cleap.Meta.Ext,
 Cleap.Meta.Goodness,
 Cleap.Meta.Keys,
 Cleap.Meta.Legal,
 Cleap.Meta.LetNames,
 Cleap.Meta.Lift,
 Cleap.Meta.Messages,
 Cleap.Meta.MonoTac,
 Cleap.Meta.Names,
 Cleap.Meta.PairGen,
 Cleap.Meta.PairTarget,
 Cleap.Meta.ParamEvidence,
 Cleap.Meta.Plan,
 Cleap.Meta.Reason,
 Cleap.Meta.Shape,
 Cleap.Meta.Surface,
 Cleap.Meta.Types,
 Cleap.Meta.Typing,
 Cleap.Placeholders,
 Cleap.Prelude,
 Cleap.PreludeAlts,
 Cleap.PreludeProofs,
 Cleap.PreludeTyping,
 Cleap.Source.CaseRefine,
 Cleap.Source.Checked,
 Cleap.Source.Recursion,
 Cleap.Source.RecursionTwo,
 Cleap.Source.Renaming,
 Cleap.Source.Semantics,
 Cleap.Source.Syntax,
 Cleap.Source.Unknowns,
 Cleap.Source.Value,
 Cleap.Source.Witnesses,
 Cleap.Std.Add,
 Cleap.Std.Bool,
 Cleap.Std.Ground,
 Cleap.Std.HoleSW,
 Cleap.Std.Peano,
 KicsLean.Accumulated,
 KicsLean.Agreement,
 KicsLean.AltBound,
 KicsLean.Answers,
 KicsLean.AtomGuard,
 KicsLean.AtomTheory,
 KicsLean.BoolUnifyMono,
 KicsLean.Branch,
 KicsLean.BranchDelivery,
 KicsLean.BranchPrune,
 KicsLean.BranchRounds,
 KicsLean.BranchSearch,
 KicsLean.BranchTransport,
 KicsLean.Canonize,
 KicsLean.Capability,
 KicsLean.Capsule,
 KicsLean.CapsuleCount,
 KicsLean.Completeness,
 KicsLean.Constrained,
 KicsLean.Core,
 KicsLean.CountDerivations,
 KicsLean.Derive,
 KicsLean.Equality,
 KicsLean.ExactStore,
 KicsLean.Fair,
 KicsLean.FairDiscovery,
 KicsLean.FairSound,
 KicsLean.GoodGeneric,
 KicsLean.Goodness,
 KicsLean.IndexedRounds,
 KicsLean.Instances,
 KicsLean.IntervalCloser,
 KicsLean.Invariants,
 KicsLean.KeyShape,
 KicsLean.Legal,
 KicsLean.LegalHole,
 KicsLean.Levels,
 KicsLean.Lifted,
 KicsLean.Linear,
 KicsLean.LocalDiscovery,
 KicsLean.Meaning,
 KicsLean.MonoGeneric,
 KicsLean.MonoSem,
 KicsLean.Nth,
 KicsLean.Numerals,
 KicsLean.OpenAnswer,
 KicsLean.Order,
 KicsLean.PairField,
 KicsLean.Parallel,
 KicsLean.Prepare,
 KicsLean.Printing,
 KicsLean.Products,
 KicsLean.Proofs,
 KicsLean.RefSolver,
 KicsLean.Reference,
 KicsLean.Rigid,
 KicsLean.RigidCond,
 KicsLean.RigidGood,
 KicsLean.RigidMono,
 KicsLean.RigidProofs,
 KicsLean.Schedule,
 KicsLean.ScopedRepair,
 KicsLean.Search,
 KicsLean.SearchSound,
 KicsLean.SemLemmas,
 KicsLean.Solver,
 KicsLean.SolverProgress,
 KicsLean.SortedAnswers,
 KicsLean.SortedGeneric,
 KicsLean.SortedModel,
 KicsLean.SortedSearch,
 KicsLean.SortedUnify,
 KicsLean.Sorts,
 KicsLean.SplitComplete,
 KicsLean.StoreBuilt,
 KicsLean.Transport,
 KicsLean.Unification,
 KicsLean.WellScoped]
-/
#guard_msgs in
run_meta do logInfo m!"{← closure}"

end Cleap.Bridge.PairRouteClient
