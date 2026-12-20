import Cleap.Bridge.B6ConflictA
import Cleap.Bridge.B6ConflictB
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Cleap.Bridge.B6ConflictAB: reuse refused while a slot is in conflict (step B6, Codex on PR 167)

Both imports fill `b6c`'s certification slot. `slotFind` picks one by import order, so a request
that found its own `b6c.certified` there would report a reuse the inspection refuses. The request is
refused, naming the conflict.
-/

namespace Cleap.Bridge.B6Conflict

/--
error: #logic_derive_claims: `Cleap.Bridge.B6Conflict.b6c.certified` is not reused while a slot of `Cleap.Bridge.B6Conflict.b6c` is in conflict: logic: the slot `certified` of `Cleap.Bridge.B6Conflict.b6c` is filled by 2 registrations, none of which replaces the others: `Cleap.Bridge.B6Conflict.b6c.certified` (module `Cleap.Bridge.B6ConflictA`), `Cleap.Bridge.B6Conflict.b6c_cert` (module `Cleap.Bridge.B6ConflictB`); imported modules that fill one slot are diagnosed at the first command that reads it (Y6 of doc/TASK-B5.md)
-/
#guard_msgs in
#logic_derive_claims b6c

end Cleap.Bridge.B6Conflict
