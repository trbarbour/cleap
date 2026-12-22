import Cleap.Bridge.G12Claims
import Audit.Registration
import Cleap.Bridge.E8Rollback

/-!
# Registration fixture: `#logic_claims_table` (step G12.4)

CR1 and CA1 of doc/CHECKS.md for the request of `Cleap.Bridge.G12Claims`. It runs the generators and
restores the state, so it leaves no declaration, on success or failure. The refusals of a list with a
kind missing or repeated are here too. The full table is in `Cleap/Bridge/G12Table.lean`.
-/

open Cleap.Std (N)
open Cleap.Std.N
open Cleap.Source (Val)

namespace Cleap.Bridge.E5Fixtures.ClaimsTable

set_option guard_msgs.diff false

@[logic] def regT : N :=
  let z : N := N.zero <|> N.succ N.zero; z

@[logic] def regT' : N :=
  let z : N := N.succ N.zero <|> N.zero; z

/--
info: rollback: command `Cleap.Bridge.ClaimsTable.elabLogicClaimsTable`: the injected kernel failure after its own work left nothing (no declaration, no recovery axiom, no extension entry); the retry under the same names adds 0 declarations
-/
#guard_msgs in
#e8_rollback command Cleap.Bridge.ClaimsTable.elabLogicClaimsTable in
#logic_claims_table (part) regT at [] (.ofNat 1)

/--
info: | input | result | private bindings | guard | pairing | graph | claims | point |
|---|---|---|---|---|---|---|---|
| closed | number | choice | no guard | yes | yes | yes | yes |
a part of the table: 1 of 38 kinds
---
info: registration: command `Cleap.Bridge.ClaimsTable.elabLogicClaimsTable`: recorded 0, types 0, source 0, auxiliaries 0, known 0, remainder 0
-/
#guard_msgs in
#registration_check command Cleap.Bridge.ClaimsTable.elabLogicClaimsTable in
#logic_claims_table (part) regT at [] (.ofNat 1)

-- The generators ran, and none of what they emitted is left.
/--
error: Unknown identifier `regT.graph_iff`
-/
#guard_msgs in
#check regT.graph_iff

/--
error: #logic_claims_table: no representative of 37 kind(s): (closed, number, none, no guard), (closed, number, free, no guard), (closed, number, free, guard), (closed, number, deterministic, no guard), (closed, number, deterministic, guard), (closed, number, choice, guard), (closed, number, always failing, no guard), (closed, number, always failing, guard), (closed, pair, none, no guard), (closed, pair, free, no guard), (closed, pair, free, guard), (closed, pair, deterministic, no guard), (closed, pair, deterministic, guard), (closed, pair, choice, no guard), (closed, pair, choice, guard), (closed, pair, always failing, no guard), (closed, pair, always failing, guard), (public, number, none, no guard), (public, number, none, guard), (public, number, free, no guard), (public, number, free, guard), (public, number, deterministic, no guard), (public, number, deterministic, guard), (public, number, choice, no guard), (public, number, choice, guard), (public, number, always failing, no guard), (public, number, always failing, guard), (public, pair, none, no guard), (public, pair, none, guard), (public, pair, free, no guard), (public, pair, free, guard), (public, pair, deterministic, no guard), (public, pair, deterministic, guard), (public, pair, choice, no guard), (public, pair, choice, guard), (public, pair, always failing, no guard), (public, pair, always failing, guard)
-/
#guard_msgs in
#logic_claims_table regT at [] (.ofNat 1)

/--
error: #logic_claims_table: `Cleap.Bridge.E5Fixtures.ClaimsTable.regT'` and `Cleap.Bridge.E5Fixtures.ClaimsTable.regT` are both of the kind (closed, number, choice, no guard)
-/
#guard_msgs in
#logic_claims_table (part) regT at [] (.ofNat 1); regT' at [] (.ofNat 1)

end Cleap.Bridge.E5Fixtures.ClaimsTable
