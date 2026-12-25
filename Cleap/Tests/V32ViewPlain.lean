import Cleap.Bridge.V23Fixtures
import Cleap.Bridge.V24Checker
import Cleap.Bridge.V32Inspect

/-!
# Cleap.Tests.V32ViewPlain: one declaration, seen from a module with nothing of its own in scope (step V32.3)

doc/TASK-LEAN-PARALLEL-478.md, V32 item 3. `Cleap.Tests.V32ViewLocal` asks the same of the same declaration, with
the same imports.
-/

namespace Cleap.Tests.V32ViewPlain

open Lean Meta
open Cleap.Bridge.V32Inspect (units inspect)

/--
info: List.filter
  names: named
  production: proved, by List.filter.occObl
---
info: Cleap.Bridge.V23Lams.reject
  names: named
  production: proved, by Cleap.Bridge.V23Lams.reject.occObl
---
info: Cleap.Bridge.V23Lams.inside
  names: named
  production: proved, by Cleap.Bridge.V23Lams.inside.occObl
---
info: Cleap.Bridge.V23Lams.redex
  names: named
  production: proved, by Cleap.Bridge.V23Lams.redex.occObl
-/
#guard_msgs in
#eval show MetaM Unit from do
  for m in units do
    let production ← match ← Cleap.Meta.PairGen.checkedUnit m.level with
      | .proved c => pure s!"proved, by {c.thm}"
      | .withheld why => pure s!"withheld: {why.takeWhile (· != '\n')}"
      | .none => pure "no checker"
    logInfo m!"{m.unit}\n  names: {(inspect (← getEnv) units m).text}\n  production: {production}"

end Cleap.Tests.V32ViewPlain
