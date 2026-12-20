import Cleap.Bridge.B6ConflictBase
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-! # Cleap.Bridge.B6ConflictA: the generator fills `b6c`'s certification slot. -/

namespace Cleap.Bridge.B6Conflict

/--
info: #logic_derive_claims Cleap.Bridge.B6Conflict.b6c at Cleap.Bridge.defaultSchedule:
  Cleap.Bridge.B6Conflict.b6c.certified: added, registered as `certified`
  Cleap.Bridge.B6Conflict.b6c.sound: added, registered as `sound`
  Cleap.Bridge.B6Conflict.b6c.covered: added, registered as `covered`
  Cleap.Bridge.B6Conflict.b6c.correct: added
-/
#guard_msgs in
#logic_derive_claims b6c

end Cleap.Bridge.B6Conflict
