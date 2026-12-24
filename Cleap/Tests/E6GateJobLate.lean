import Cleap.Tests.E6GateFixture
open Cleap.Std (N)

/-!
# Cleap.Tests.E6GateJobLate: a bypass declared after the gate audit (step E6.1)

A job that runs `#count_gate_audit` and then declares a gate by hand. The audit's pin lists no
bypass, because the bypass doesn't exist yet when it runs. `lake exe coverage --expect
Cleap.Tests.E6GateJobLate --job Cleap.Tests.E6GateJobLate` must name `lateBypass`: what counts as
audited is what the audit reported when it ran (the gate audit's own record), not the job's final environment
(`scripts/test-checks.sh` §7).
-/

open Cleap.Std (N)
open KicsLean (HoleFreeRuns)

namespace Cleap.Tests.E6GateJobLate

/-- info: count gate audit: 1 gates declared by `count_gate`; made without it: [] -/
#guard_msgs in
#count_gate_audit

/-- A gate made by hand after the audit ran. -/
theorem lateBypass (P : KicsLean.Refining N.L) (h : HoleFreeRuns P) : KicsLean.CountGate P := by
  constructor
  · exact h
  · infer_instance

end Cleap.Tests.E6GateJobLate
