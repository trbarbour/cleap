import Cleap.Tests.REP151BSearch0

/-!
# Cleap.Tests.REP151BSearch1: the kernel accepts the searches, part 2 of 2 (step REP151B)

doc/trace/REP151B.md; results in doc/reports/REPORT-REP151B.md. The others over six fields, and all over seven fields.
-/

namespace Cleap.Tests.REP151B

open Cleap.Trace.Obs.FieldsEnv Reuse Open
open REP150 (S₆ good₆)

set_option Elab.async false
set_option maxRecDepth 100000

theorem six₂ : piece S₆ 11 46 53 six = true := by decide +kernel

theorem seven₀ : piece S₇ 14 0 1 sevenCodes = true := by decide +kernel
theorem seven₁ : piece S₇ 14 1 1 sevenCodes = true := by decide +kernel
theorem seven₂ : piece S₇ 14 2 4 sevenCodes = true := by decide +kernel

end Cleap.Tests.REP151B
