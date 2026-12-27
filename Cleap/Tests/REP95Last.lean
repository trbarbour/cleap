import Cleap.Tests.REP95Data

/-!
# Cleap.Tests.REP95Last: the last part of the search in the kernel (step REP95)

doc/TASK-LEAN-AFTER-976.md. From the middle of the longest search to its end.
-/

namespace Cleap.Tests.REP95

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Missing Reuse

theorem second_half : walk (S₆.rows 11) (hard.drop half) middle = some [] := by decide +kernel

end Cleap.Tests.REP95
