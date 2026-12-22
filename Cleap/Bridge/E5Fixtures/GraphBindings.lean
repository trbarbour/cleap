import Cleap.Bridge.G12Bindings
import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback

/-!
# Registration fixture: `#logic_graph_bindings` (step G12.3)

CR1 and CA1 of doc/CHECKS.md for the request of `Cleap.Bridge.G12Bindings`: what it emits against what
it records, and an injected kernel failure after its work that leaves nothing, with a retry.
-/

open Cleap.Std (N)
open Cleap.Std.N

namespace Cleap.Bridge.E5Fixtures.GraphBindings

set_option linter.unusedVariables false in
@[logic] def regB : N × N :=
  let z : N := N.zero <|> N.succ N.zero; let _w : N := failed; (z, z)

set_option linter.unusedVariables false in
@[logic] def regN : N :=
  let z : N := N.zero <|> N.succ N.zero; let _w : N := failed; z

#logic_graph regB
#logic_graph regN

/--
info: rollback: command `Cleap.Bridge.GraphBindings.elabLogicGraphBindings`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 2 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphBindings.elabLogicGraphBindings in
#logic_graph_bindings regB

/--
info: #logic_graph_bindings Cleap.Bridge.E5Fixtures.GraphBindings.regN: regN.bindings, 2 private binding(s)
  z: a shared choice, decided at [[0]]
  _w: always fails, read as the undefined value
regN.bindingsRead: the graph's route reads them so, proved from its source term
---
info: registration: command `Cleap.Bridge.GraphBindings.elabLogicGraphBindings`: recorded 2, types 0, source 0, auxiliaries 0, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.GraphBindings.regN.bindings (Cleap.Meta.generatedExt)
  recorded Cleap.Bridge.E5Fixtures.GraphBindings.regN.bindingsRead (Cleap.Meta.generatedProofExt)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphBindings.elabLogicGraphBindings in
#logic_graph_bindings regN

end Cleap.Bridge.E5Fixtures.GraphBindings
