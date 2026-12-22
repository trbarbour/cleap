import Cleap.Bridge.G12Claims
import Audit.RegistrationCheck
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
a part of the table: 1 of 40 kinds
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
error: #logic_claims_table: no representative of 39 kind(s): (closed, number, none, no guard), (closed, number, none, guard), (closed, number, free, no guard), (closed, number, free, guard), (closed, number, deterministic, no guard), (closed, number, deterministic, guard), (closed, number, choice, guard), (closed, number, always failing, no guard), (closed, number, always failing, guard), (closed, pair, none, no guard), (closed, pair, none, guard), (closed, pair, free, no guard), (closed, pair, free, guard), (closed, pair, deterministic, no guard), (closed, pair, deterministic, guard), (closed, pair, choice, no guard), (closed, pair, choice, guard), (closed, pair, always failing, no guard), (closed, pair, always failing, guard), (public, number, none, no guard), (public, number, none, guard), (public, number, free, no guard), (public, number, free, guard), (public, number, deterministic, no guard), (public, number, deterministic, guard), (public, number, choice, no guard), (public, number, choice, guard), (public, number, always failing, no guard), (public, number, always failing, guard), (public, pair, none, no guard), (public, pair, none, guard), (public, pair, free, no guard), (public, pair, free, guard), (public, pair, deterministic, no guard), (public, pair, deterministic, guard), (public, pair, choice, no guard), (public, pair, choice, guard), (public, pair, always failing, no guard), (public, pair, always failing, guard)
-/
#guard_msgs in
#logic_claims_table regT at [] (.ofNat 1)

/--
error: #logic_claims_table: `Cleap.Bridge.E5Fixtures.ClaimsTable.regT'` and `Cleap.Bridge.E5Fixtures.ClaimsTable.regT` are both of the kind (closed, number, choice, no guard)
-/
#guard_msgs in
#logic_claims_table (part) regT at [] (.ofNat 1); regT' at [] (.ofNat 1)

/-! A theorem from before is not taken for one that the table generated: here a point decision for another
result. The request in the list is ill typed, and must not be reported as decided. -/

@[logic] def regP : N :=
  let z : N := N.zero <|> N.succ N.zero; z

#guard_msgs (drop info) in
#logic_graph regP
#guard_msgs (drop info) in
#logic_graph_decide regP [] (.ofNat 1) as claimsTablePoint

/--
error: #logic_claims_table: `Cleap.Bridge.E5Fixtures.ClaimsTable.regP.graph_iff` exists already: the table runs the generators itself, on a representative without generated theorems
-/
#guard_msgs in
#logic_claims_table (part) regP at [] (.pair (.ofNat 1) (.ofNat 1))

/-! A closed query without a binding can have a guard. -/

@[logic] def regG : N := Logic.atom (α := N) .le (.nil (Int.negSucc 0)) &> N.zero

/--
info: | input | result | private bindings | guard | pairing | graph | claims | point |
|---|---|---|---|---|---|---|---|
| closed | number | none | guard | yes | yes | yes | yes |
a part of the table: 1 of 40 kinds
-/
#guard_msgs in
#logic_claims_table (part) regG at [] (.ofNat 0)

end Cleap.Bridge.E5Fixtures.ClaimsTable
