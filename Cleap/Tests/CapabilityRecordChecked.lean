import Cleap.Bridge.ExtractRecTests
import Cleap.Bridge.CheckedPaired
import Cleap.Meta.Capability

/-!
# The capability record: a checked conditional's instance is evidence (step B1: E2)

`afbF` reads a checked subtraction; the reader resolves it through the `CheckedOp` instance
`subQ_monus` (step V2.4). Before step B1 the reader dropped the instance term. Now one read gives
the term and the instances it chose (`readSource`, reached through `sourceReaderHook`), and
registration builds the fixed statement and its evidence from that read (`statementOf`, R4 of
doc/TASK-B1.md). Here a real registration is checked through its stored record.
-/

namespace Cleap.Tests.CapabilityRecordChecked

open Cleap.Bridge Cleap.Bridge.CheckedPaired

/-- `afbF`'s raw pairing at the fixed statement: the reader's term is `afbfT`. -/
@[logic_capability afbF sourceRaw]
theorem afbF_sourceRaw : SourceLevelRaw (source% afbF) Faithful.enc afbF.R.run :=
  Cleap.Bridge.ExtractRecTests.t4_afbF ▸ afbF_paired

/--
info: Cleap.Bridge.CheckedPaired.afbF: program Cleap.Bridge.CheckedPaired.afbF.L; typing context: generated (Cleap.Bridge.CheckedPaired.afbF.ctx)
  relation proved: raw (sourceRaw)
  classification (the reader's, of the query): binding
  sourceRaw: Cleap.Tests.CapabilityRecordChecked.afbF_sourceRaw; declaration: by hand; registration: by hand (an attribute); evidence: [Cleap.Tests.CapabilityRecordChecked.afbF_sourceRaw, Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.CheckedOps.subQ_monus]; axioms: propext + Quot.sound
-/
#guard_msgs in #logic_record afbF

end Cleap.Tests.CapabilityRecordChecked
