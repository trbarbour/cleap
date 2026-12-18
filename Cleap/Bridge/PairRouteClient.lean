import Cleap.Meta.PairGen

/-!
# Cleap.Bridge.PairRouteClient: the framework without the examples (step V5.1, test I2)

doc/TASK-V5.md I2; Fable's ruling on V5.1. This module imports only the framework: the route
(`Cleap.Bridge.PairRoute`), the generator's rules (`Cleap.Bridge.PairGenRules`) and the generator
(`Cleap.Meta.PairGen`). It checks that the route lemmas are in scope, that no module defining a
query of a record is imported and no such query resolves, and it pins, as a ratchet, the modules of
the closure that still define a closed `@[logic]` declaration (fixture queries of the test tree
under the pairing theory: REPORT-V5's layering finding) and the number of registrations in scope.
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
      `Cleap.Bridge.PairGenReg, `Cleap.Bridge.PairGenTests, `Cleap.Bridge.ClaimsTests] do
    if env.header.moduleNames.contains m then throwError "I2: the framework imports {m}"
  for q in [`Cleap.Bridge.LetFuelCall.call5, `Cleap.Bridge.S5Guard.call6,
      `Cleap.Bridge.S5Guard.call6U, `Cleap.Tests.S5Evidence.predQ,
      `Cleap.Bridge.PairGenTests.caseRec, `Cleap.Bridge.S5Call5.call5M] do
    if env.contains (q ++ `L) then throwError "I2: the query {q} is in scope"

/-! ## The ratchet: closed `@[logic]` declarations under the framework, and registrations -/

/-- The modules of the closure that define a closed (parameterless) `@[logic]` declaration, and
the number of registrations in scope. -/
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
info: ([Cleap.Bridge.AtomPaired,
  Cleap.Bridge.AtomPairedGen,
  Cleap.Bridge.CheckedPaired,
  Cleap.Bridge.OpenPaired,
  Cleap.Bridge.PairRecGen,
  Cleap.Bridge.V2Regressions,
  Cleap.Tests.AtomSurface,
  Cleap.Tests.Constrained,
  Cleap.Tests.Constraints,
  Cleap.Tests.ExactStore,
  Cleap.Tests.Milestone,
  Cleap.Tests.OpenAnswer,
  Cleap.Tests.Precondition,
  Cleap.Tests.Rigid,
  Cleap.Tests.Sharing],
 4)
-/
#guard_msgs in
run_meta do logInfo m!"{← debt}"

end Cleap.Bridge.PairRouteClient
