import Cleap.Meta.AuditChecks
import Cleap.Bridge.AuditAllImports
import Cleap.Bridge.P15Tests

/-!
# Cleap.Bridge.P15Inventory: the programs without keys, classified (step P15.1; step P17.3)

doc/TASK-P15.md P15.1 (X1, X2), doc/TASK-P17.md S6–S8. Test module over everything the audit job
imports (`Cleap.Bridge.AuditAll`) and the P15 tests.

The three classes (X1): **inapplicable**, nothing is owed (a query without a supply has no root
region, so no `keyCons`); **missing proof**, the walk or a type's key lemmas don't reach it;
**dependent**, it fails only because a function it calls has no keys (its cause is its root's,
followed through the callees). A program of the second or third class is neither known
key-consistent nor known inconsistent (X2): the classification says what proof is missing, nothing
more.

Until step P17 this module pinned the table with its totals, a fact about the whole tree that every
merge changed. Since P17.3 each module's local facts are pinned in its own file
(`Audit/pins/keys/<Module>.pin`, checked by `lake exe coverage`, which prints the totals and never
pins them), and this module keeps only a count-free verdict: every dependent's chain of callees
ends at a local fact, with no cycle (`keysChainGaps`).
-/

open Lean Elab Command Cleap.Meta in
run_cmd do
  let es := keysInventory (← getEnv)
  if es.isEmpty then throwError "P17.3: the inventory is empty (a wrong import set would pass vacuously)"
  for g in keysChainGaps es do logError m!"P17.3: {g}"
