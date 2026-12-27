import Cleap.Tests.REP95Data

/-!
# Cleap.Tests.REP95First: the first part of the search in the kernel (step REP95)

doc/TASK-LEAN-AFTER-976.md. All starts but the last, and the last one up to the middle.
-/

namespace Cleap.Tests.REP95

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Missing Reuse

theorem good₆ : S₆.Good := setup_good (by decide +kernel)

theorem easy_closed : closed S₆ 11 gone starts.dropLast (cut easy []) = true := by decide +kernel

theorem first_half :
    walk (S₆.rows 11) (hard.take half) [start (S₆.look (S₆.masks 11)) last] = some middle := by decide +kernel

end Cleap.Tests.REP95
