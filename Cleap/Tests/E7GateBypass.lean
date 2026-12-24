import Cleap.Tests.CapsuleCount
open Cleap.Std (N)

/-!
# Cleap.Tests.E7GateBypass: the count gate's deliberate bypasses (step E7.2)

doc/TASK-E7.md M2, T2; REPORT-E6 F3. Three gates made without `count_gate`, which the gate audit
(`#count_gate_audit`, `Cleap/Meta/CountGate.lean`) must report. Until step E7 they lived in the
production test module `Cleap.Tests.CapsuleCount`, so the ordinary gate job (`Cleap.Bridge.AuditGates`)
had to pin them as accepted. Now they live here, a fixture (`Audit.Inventory.fixtureModules`) that no
production module imports: the ordinary job's bypass list is empty, and the coverage check requires
it to be (`lake exe coverage`, step 5). The audit below still finds all three (detection fires), and
`lake exe coverage --expect Cleap.Tests.E7GateBypass` with the ordinary jobs fails, naming them
(`scripts/test-checks.sh` §8).
-/

namespace Cleap.Tests.E7GateBypass

open Cleap.Tests
open Cleap.Tests.Exhibits
open Cleap.Tests.CapsuleCount
open KicsLean (CountedCapsule capsuleCounted HoleFreeRuns)

-- The ground reading of `Cleap.Tests.Capsule`, a local instance since step E11.1 (doc/TASK-E11.md D3).
attribute [local instance] Cleap.Tests.Capsule.instGroundReadLN

/-- A gate obtained by definitional equality: `unusedFree` (refused, R4) and `unused` compile
to the same program, so `unused`'s gate type-checks as `unusedFree`'s. The kernel sees only the
program; M3 is a property of the source. The audit must report it. -/
theorem transportFixture : KicsLean.CountGate unusedFree.R := unused.countGate

/-- A gate consumed at another program by definitional equality, with no `CountGate` in sight
(Codex on PR 66): what the audit must report. -/
def consumeFixture : CountedCapsule N := capsuleCounted unusedFree.R unused.countGate 4

/-- A gate made by hand, bypassing the source check: what the audit must report. -/
theorem bypassFixture (P : KicsLean.Refining N.L) (h : HoleFreeRuns P) : KicsLean.CountGate P := by
  constructor
  · exact h
  · infer_instance

/--
info: count gate audit: 5 gates declared by `count_gate`; made without it: [Cleap.Tests.E7GateBypass.bypassFixture, Cleap.Tests.E7GateBypass.consumeFixture, Cleap.Tests.E7GateBypass.transportFixture]
-/
#guard_msgs in #count_gate_audit

end Cleap.Tests.E7GateBypass
