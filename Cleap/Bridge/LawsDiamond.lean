import Cleap.Bridge.B5Tests

/-!
# Cleap.Bridge.LawsDiamond: laws replaced in one import, facts of the old laws in another

Codex on PR 158 (Y6 of doc/TASK-B5.md). Module B replaces a query's view laws with another view;
module C, importing only the original, registers facts against the old laws. A module importing
both sees one live registration in each slot, so the slot rule passes; the facts no longer agree with
the laws, and every reader refuses. The two imports are simulated by adding the entries as an import
adds them: `oneTwoB_lawsNone` in the laws' slot, replacing `oneTwoB_laws'`.
-/

namespace Cleap.Bridge.LawsDiamond

open Cleap.Bridge.B5Tests

run_meta Lean.modifyEnv (fun env =>
  let key := Cleap.Meta.viewKey `Cleap.Bridge.B5Tests.oneTwoB
  Cleap.Meta.replacedExt.addEntry (Cleap.Meta.capabilityExt.addEntry env (key, ``oneTwoB_lawsNone))
    (Cleap.Meta.replacedKey key ``oneTwoB_laws', ``oneTwoB_lawsNone))

/-- error: logic: `Cleap.Bridge.B5Tests.oneTwoB_covered` was checked against other laws of a supplied view than `Cleap.Bridge.B5Tests.oneTwoB_lawsNone`, the registered laws of `Cleap.Bridge.B5Tests.oneTwoB` (imported modules disagree; Y6 of doc/TASK-B5.md); register it again against `Cleap.Bridge.B5Tests.oneTwoB_lawsNone`, or keep the laws it was checked against -/
#guard_msgs in
#logic_claims oneTwoB

/-- error: logic: `Cleap.Bridge.B5Tests.oneTwoB_covered` was checked against other laws of a supplied view than `Cleap.Bridge.B5Tests.oneTwoB_lawsNone`, the registered laws of `Cleap.Bridge.B5Tests.oneTwoB` (imported modules disagree; Y6 of doc/TASK-B5.md); register it again against `Cleap.Bridge.B5Tests.oneTwoB_lawsNone`, or keep the laws it was checked against -/
#guard_msgs in
#logic_record oneTwoB

/-- error: logic: `Cleap.Bridge.B5Tests.oneTwoB_covered` was checked against other laws of a supplied view than `Cleap.Bridge.B5Tests.oneTwoB_lawsNone`, the registered laws of `Cleap.Bridge.B5Tests.oneTwoB` (imported modules disagree; Y6 of doc/TASK-B5.md); register it again against `Cleap.Bridge.B5Tests.oneTwoB_lawsNone`, or keep the laws it was checked against -/
#guard_msgs in
#logic_capabilities oneTwoB

/-- error: logic: `Cleap.Bridge.B5Tests.oneTwoB_covered` was checked against other laws of a supplied view than `Cleap.Bridge.B5Tests.oneTwoB_lawsNone`, the registered laws of `Cleap.Bridge.B5Tests.oneTwoB` (imported modules disagree; Y6 of doc/TASK-B5.md); register it again against `Cleap.Bridge.B5Tests.oneTwoB_lawsNone`, or keep the laws it was checked against -/
#guard_msgs in
example := logic_correct% oneTwoB

end Cleap.Bridge.LawsDiamond
