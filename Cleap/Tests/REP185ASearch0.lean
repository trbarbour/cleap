import Cleap.Tests.REP185ACheck

/-!
# Cleap.Tests.REP185ASearch0: the searches from number 0 on (step REP185A)

doc/trace/REP185A.md. Each proof takes the kernel about 20 seconds at most, so that a checker that keeps what it evaluates needs little memory.
-/

namespace Cleap.Tests.REP185A

set_option Elab.async false
set_option maxRecDepth 100000

theorem ends_0 : ends 0 9 = true := by decide +kernel
theorem ends_9 : ends 9 4 = true := by decide +kernel
theorem ends_13 : ends 13 19 = true := by decide +kernel
theorem ends_32 : ends 32 13 = true := by decide +kernel
theorem ends_45 : ends 45 2 = true := by decide +kernel
theorem ends_47 : ends 47 12 = true := by decide +kernel

end Cleap.Tests.REP185A
