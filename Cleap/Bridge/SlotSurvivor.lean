import Cleap.Bridge.B5Tests

/-!
# Cleap.Bridge.SlotSurvivor: a replaced theorem imported after its replacement

Codex on PR 158 (Y6 of doc/TASK-B5.md). Two modules register the same theorem `oneQ_certA` in
`oneQ`'s certification slot; a third, importing one of them, replaces it with `oneQ_certB`. A module
that imports the third before the other gets `oneQ_certA` as the last merged entry. Readers take the
registration that survives (`slotFind`), with its own records, so the import order doesn't matter.
The late import is simulated by adding its entry as an import adds it.
-/

namespace Cleap.Bridge.SlotSurvivor

open Cleap.Bridge.B5Tests

run_meta Lean.modifyEnv (fun env =>
  Cleap.Meta.capabilityExt.addEntry env (`Cleap.Bridge.B5Tests.oneQ.certified, ``oneQ_certA))

/--
info: Cleap.Bridge.B5Tests.oneQ:
  certified: proved by Cleap.Bridge.B5Tests.oneQ_certB (registered); typed certification: the conjunction with typing (`Cleap.Bridge.B5Tests.oneQ.typed`, generated)
  covered: proved by Cleap.Bridge.B5Tests.oneQ_covered (registered); schedule: Cleap.Bridge.B5Tests.ctlSched; specification: the reader's; every observation; threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model
  sound: unsupported: no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation
-/
#guard_msgs in
#logic_claims oneQ

/-- info: merged: some (Cleap.Bridge.B5Tests.oneQ_certA); survivor: some (Cleap.Bridge.B5Tests.oneQ_certB) -/
#guard_msgs in
run_meta do
  let env ← Lean.getEnv
  Lean.logInfo m!"merged: {Cleap.Meta.findIn Cleap.Meta.capabilityExt env `Cleap.Bridge.B5Tests.oneQ.certified}; survivor: {Cleap.Meta.slotFind env `Cleap.Bridge.B5Tests.oneQ.certified}"

end Cleap.Bridge.SlotSurvivor
