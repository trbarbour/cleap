import Cleap.Bridge.V23Fixtures
import Cleap.Bridge.V24Checker
import Cleap.Bridge.V32Inspect

/-!
# Cleap.Tests.V32ViewLocal: the same declaration, seen from a module with declarations of its own (step V32.3)

doc/TASK-LEAN-PARALLEL-478.md, V32 item 3. The imports are those of `Cleap.Tests.V32ViewPlain`. What this module adds
is local to a section: nothing of it reaches a module that imports this one. Neither changes the four theorems or
their units, and the names that they are about are the same. Production answers otherwise.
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
  production: withheld: outside the class: the occurrences of `List.filter.G` cannot be read: its matcher `List.filter.M1.L` may run a continuation otherwise than once: `List.filter.M1.G
---
info: Cleap.Bridge.V23Lams.reject
  names: named
  production: withheld: outside the class: the occurrences of `Cleap.Bridge.V23Lams.reject.G` cannot be read: its matcher `Cleap.Bridge.V23Lams.reject.M1.L` may run a continuation otherwise than once: `Cleap.Bridge.V23Lams.reject.M1.G
---
info: Cleap.Bridge.V23Lams.inside
  names: named
  production: withheld: outside the class: the occurrences of `Cleap.Bridge.V23Lams.inside.G` cannot be read: its matcher `Cleap.Bridge.V23Lams.inside.M1.L` may run a continuation otherwise than once: `Cleap.Bridge.V23Lams.inside.M1.G
---
info: Cleap.Bridge.V23Lams.redex
  names: named
  production: withheld: outside the class: the occurrences of `Cleap.Bridge.V23Lams.redex.G` cannot be read: its matcher `Cleap.Bridge.V23Lams.redex.M1.L` may run a continuation otherwise than once: `Cleap.Bridge.V23Lams.redex.M1.G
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
  production: withheld: a recursion on a list with a predicate: what it states is not the obligation of `Cleap.Bridge.V27Runs.oblSays`, so no lemma says what it means for the runs
---
info: Cleap.Bridge.V23Lams.reject
  names: named
  production: withheld: a recursion on a list with a predicate: what it states is not the obligation of `Cleap.Bridge.V27Runs.oblSays`, so no lemma says what it means for the runs
---
info: Cleap.Bridge.V23Lams.inside
  names: named
  production: withheld: a recursion on a list with a predicate: what it states is not the obligation of `Cleap.Bridge.V27Runs.oblSays`, so no lemma says what it means for the runs
---
info: Cleap.Bridge.V23Lams.redex
  names: named
  production: withheld: a recursion on a list with a predicate: what it states is not the obligation of `Cleap.Bridge.V27Runs.oblSays`, so no lemma says what it means for the runs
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
