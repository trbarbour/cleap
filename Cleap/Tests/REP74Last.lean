import Cleap.Tests.REP74Plan

/-!
# Cleap.Tests.REP74Last: the absent word `6, 4, 5` (step REP74)

doc/TASK-LEAN-AFTER-867.md. The other order that needs a long refutation.
-/

namespace Cleap.Tests.REP74

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Absent
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem last_case : Refuted six 6 (plan.two' 4 5) [6, 4, 5] :=
  case_sound (apart := []) (cs := certs% "45") nofun (by decide +kernel)
end Cleap.Tests.REP74
