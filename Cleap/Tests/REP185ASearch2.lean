import Cleap.Tests.REP185ACheck

/-!
# Cleap.Tests.REP185ASearch2: the searches from number 131 on (step REP185A)

doc/trace/REP185A.md. Each proof takes the kernel about 20 seconds at most, so that a checker that keeps what it evaluates needs little memory.
-/

namespace Cleap.Tests.REP185A

set_option Elab.async false
set_option maxRecDepth 100000

theorem ends_131 : ends 131 3 = true := by decide +kernel
theorem ends_134 : ends 134 7 = true := by decide +kernel
theorem ends_141 : ends 141 7 = true := by decide +kernel
theorem ends_148 : ends 148 4 = true := by decide +kernel
theorem ends_152 : ends 152 6 = true := by decide +kernel
theorem ends_158 : ends 158 5 = true := by decide +kernel

end Cleap.Tests.REP185A
