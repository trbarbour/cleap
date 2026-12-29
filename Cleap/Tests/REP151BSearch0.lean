import Cleap.Tests.REP151BSearch

/-!
# Cleap.Tests.REP151BSearch0: the kernel accepts the searches, part 1 of 2 (step REP151B)

doc/trace/REP151B.md; results in doc/reports/REPORT-REP151B.md. More than half of those over six fields.
-/

namespace Cleap.Tests.REP151B

open Cleap.Trace.Obs.FieldsEnv Reuse Open
open REP150 (S₆ good₆)

set_option Elab.async false
set_option maxRecDepth 100000

theorem six₀ : piece S₆ 11 0 12 six = true := by decide +kernel

theorem six₁ : piece S₆ 11 12 34 six = true := by decide +kernel

end Cleap.Tests.REP151B
