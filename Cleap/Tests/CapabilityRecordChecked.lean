import Cleap.Bridge.ExtractRecTests
import Cleap.Meta.Capability

/-!
# The capability record: a checked conditional's instance is evidence (step B1: E2)

`afbF` reads a checked subtraction; the reader resolves it through the `CheckedOp` instance
`subQ_monus` (step V2.4). The reader now returns the instances it chose
(`readerChoicesOf`, reached through `readerChoiceHook`), and the evidence of `source` and of `sourceRaw` for the query includes it
(`evidenceOf`, R4 of doc/TASK-B1.md). Before step B1 the reader dropped the instance term.
-/

namespace Cleap.Tests.CapabilityRecordChecked

open Lean Meta Cleap.Meta

/-- The evidence of each source capability of `afbF`, for a theorem named `thm`. -/
def afbFEvidence : MetaM (List Name × List Name) := do
  let q := `Cleap.Bridge.CheckedPaired.afbF
  let some P ← programOf q | throwError "no program"
  -- Reading the term is what records the reader's choices (as `statementOf` does).
  let _ ← sourceTermOf q
  return ((← evidenceOf `thm q .sourceRaw P).toList, (← evidenceOf `thm q .source P).toList)

/--
info: ([thm, Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.CheckedOps.subQ_monus],
 [thm, Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.CheckedOps.subQ_monus, Cleap.Bridge.CheckedPaired.afbF.typed])
-/
#guard_msgs in
#eval show MetaM Unit from do logInfo m!"{← afbFEvidence}"

end Cleap.Tests.CapabilityRecordChecked
