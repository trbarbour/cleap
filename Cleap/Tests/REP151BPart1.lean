import Cleap.Tests.REP151BPart0

/-!
# Cleap.Tests.REP151BPart1: each way ends in a search, part 2 of 4 (step REP151B)

doc/trace/REP151B.md; results in doc/reports/REPORT-REP151B.md. The numbers: from which of the 1,057 ways for three fields, how many of
them, and where their hints begin. The four modules import each other in a row, so that only one of them needs its memory at a time.
-/

namespace Cleap.Tests.REP151B

set_option Elab.async false
set_option maxRecDepth 100000

theorem part₂ : covered 220 260 962 = true := by decide +kernel

theorem part₃ : covered 480 120 1122 = true := by decide +kernel

end Cleap.Tests.REP151B
