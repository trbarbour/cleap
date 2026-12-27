import Cleap.Bridge.REP74Find
import Cleap.Bridge.REP74Reduce

/-!
# Cleap.Tests.REP74Plan: which faces fit (step REP74)

doc/TASK-LEAN-AFTER-867.md. The six tables, and the check in the kernel of the lists of faces that fit.
-/

namespace Cleap.Tests.REP74

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Absent
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def six : List (Tree Word) := trees%
def plan : Plan := plan%
theorem near_ok : plan.nearOk six 6 = true := by decide +kernel
theorem two_ok : plan.twoOk six 6 = true := by decide +kernel
theorem three_ok : plan.threeOk six 6 = true := by decide +kernel
theorem four_ok : plan.fourOk six 6 = true := by decide +kernel
theorem plan_ok : plan.Ok six 6 := ⟨near_ok, two_ok, three_ok, four_ok⟩
end Cleap.Tests.REP74
