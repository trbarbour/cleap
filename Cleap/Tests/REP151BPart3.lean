import Cleap.Tests.REP151BPart2

/-!
# Cleap.Tests.REP151BPart3: each way ends in a search, part 4 of 4 (step REP151B)

doc/trace/REP151B.md; results in doc/reports/REPORT-REP151B.md. The numbers: from which of the 1,057 ways for three fields, how many of
them, and where their hints begin. The four modules import each other in a row, so that only one of them needs its memory at a time.
-/

namespace Cleap.Tests.REP151B

open Cleap.Trace.Obs.FieldsEnv Reuse

set_option Elab.async false
set_option maxRecDepth 100000

theorem part₆ : covered 900 60 2518 = true := by decide +kernel

/-- The last part has all others. -/
theorem part₇ : covers (Tree.build 10 sixes) (Tree.build 5 sevens) ((begun.drop 960).flatMap (after others₄)) (hints.drop 2997) = true := by
  decide +kernel

end Cleap.Tests.REP151B
