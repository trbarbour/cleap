import Cleap.Tests.REP151BSeven

/-!
# Cleap.Tests.REP151BPart0: each way ends in a search, part 1 of 4 (step REP151B)

doc/trace/REP151B.md; results in doc/reports/REPORT-REP151B.md. The numbers: from which of the 1,057 ways for three fields, how many of
them, and where their hints begin. The four modules import each other in a row, so that only one of them needs its memory at a time.
-/

namespace Cleap.Tests.REP151B

set_option Elab.async false
set_option maxRecDepth 100000

theorem part₀ : covered 0 70 0 = true := by decide +kernel

theorem part₁ : covered 70 150 530 = true := by decide +kernel

end Cleap.Tests.REP151B
