import Cleap.Bridge.GraphDecide
import Audit.RegistrationCheck
import Cleap.Bridge.E8Rollback

/-!
# Registration fixture: `#logic_graph_decide` (step G10.2)

CR1 and CA1 of doc/CHECKS.md for the request of `Cleap.Bridge.GraphDecide`: what it emits against what
it records, and an injected kernel failure after its work that leaves nothing, with a retry.
-/

open Cleap.Std (N)
open Cleap.Std.N

namespace Cleap.Bridge.E5Fixtures.GraphDecide

set_option linter.unusedVariables false in
@[logic] def regQ : N × N :=
  let p : N × N := free; let z : N := N.zero <|> N.succ N.zero; atom!(p.1 ≤ p.2) &> (z, z)

#logic_pair_source regQ
#logic_graph regQ public p

/--
info: rollback: command `Cleap.Bridge.GraphDecide.elabLogicGraphDecide`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 3 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.GraphDecide.elabLogicGraphDecide in
#logic_graph_decide regQ [0, 0] (.pair (.ofNat 0) (.ofNat 1)) as r1

/--
info: #logic_graph_decide Cleap.Bridge.E5Fixtures.GraphDecide.regQ: Cleap.Bridge.E5Fixtures.GraphDecide.regQ.r2: the result is in the graph at the input (a witness among the 2 case(s) of the shared choice(s) [z], by `decide`)
---
info: registration: command `Cleap.Bridge.GraphDecide.elabLogicGraphDecide`: recorded 1, types 0, source 0, auxiliaries 2, known 0, remainder 0
  recorded Cleap.Bridge.E5Fixtures.GraphDecide.regQ.r2 (Cleap.Meta.generatedProofExt)
  auxiliary private _simp_<n> (tactic lemma of Cleap.Bridge.E5Fixtures.GraphDecide.regQ.r2)
  auxiliary private _simp_<n> (tactic lemma of Cleap.Bridge.E5Fixtures.GraphDecide.regQ.r2)
-/
#guard_msgs in
#registration_check command Cleap.Bridge.GraphDecide.elabLogicGraphDecide in
#logic_graph_decide regQ [0, 0] (.pair (.ofNat 1) (.ofNat 1)) as r2

end Cleap.Bridge.E5Fixtures.GraphDecide
