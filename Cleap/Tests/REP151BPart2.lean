import Cleap.Tests.REP151BPart1

/-!
# Cleap.Tests.REP151BPart2: each way ends in a search, part 3 of 4 (step REP151B)

doc/trace/REP151B.md; results in doc/reports/REPORT-REP151B.md. The numbers: from which of the 1,057 ways for three fields, how many of
them, and where their hints begin. The four modules import each other in a row, so that only one of them needs its memory at a time.
-/

namespace Cleap.Tests.REP151B

set_option Elab.async false
set_option maxRecDepth 100000

theorem part₄ : covered 600 160 1718 = true := by decide +kernel

theorem part₅ : covered 760 140 2169 = true := by decide +kernel

end Cleap.Tests.REP151B
