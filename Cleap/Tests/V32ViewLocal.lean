import Cleap.Bridge.V23Fixtures
import Cleap.Bridge.V24Checker
import Cleap.Bridge.V32Inspect

/-!
# Cleap.Tests.V32ViewLocal: the same declaration, seen from a module with declarations of its own (step V32.3)

doc/TASK-LEAN-PARALLEL-478.md, V32 item 3. The imports are those of `Cleap.Tests.V32ViewPlain`. What this module adds
is local to a section: nothing of it reaches a module that imports this one. Neither changes the four theorems or
their units, and the names that they are about are the same. At b3d20536 production withheld all four units in both
sections. Since step V33 it takes nothing from this scope, and its answers are those of the other module.
-/

namespace Cleap.Tests.V32ViewLocal

open Lean Meta
open Cleap.Bridge.V32Inspect (units inspect)

/-- What the names are, and what production says, of the four units. -/
def view : MetaM Unit := do
  for m in units do
    let production ← match ← Cleap.Meta.PairGen.checkedUnit m.level with
      | .proved c => pure s!"proved, by {c.thm}"
      | .withheld why => pure s!"withheld: {why.takeWhile (· != '\n')}"
      | .none => pure "no checker"
    logInfo m!"{m.unit}\n  names: {(inspect (← getEnv) units m).text}\n  production: {production}"

/-! ## An instance for lists, found before KicsLean's -/

section
/-- KicsLean's instance, put together again. It runs what KicsLean's does. -/
local instance again {α : Type} : KicsLean.NonDet (_root_.List.L α) where
  choice := .choice
  fail := .fail
  hole := .hole
  guard := .guard
  cut := .cut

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
#eval view
end

/-! ## A notation for the obligation -/

section
local macro_rules
  | `($f:ident $a $b $c $d $e) =>
    if f.getId.eraseMacroScopes == `Cleap.Bridge.V23Rec.Obl then
      `(id (@Cleap.Bridge.V23Rec.Obl _ _ $a $b $c $d $e))
    else Lean.Macro.throwUnsupported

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
#eval view
end

-- and without them, as in the other module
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
#eval view

end Cleap.Tests.V32ViewLocal
