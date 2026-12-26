import Cleap.Tests.REP74Plan

/-!
# Cleap.Tests.REP74First: the absent word `6, 0, 1` (step REP74)

doc/TASK-LEAN-AFTER-867.md. One of the two orders that need a long refutation. In a module of its own, so that the two
are compiled at the same time.
-/

namespace Cleap.Tests.REP74

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Absent
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem first_case : Refuted six 6 (plan.two' 0 1) [6, 0, 1] :=
  case_sound (apart := []) (cs := certs% "01") nofun (by decide +kernel)
end Cleap.Tests.REP74
