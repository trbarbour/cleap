import Cleap.Tests.REP185ACheck

/-!
# Cleap.Tests.REP185ASearch1: the searches from number 59 on (step REP185A)

doc/trace/REP185A.md. Each proof takes the kernel about 20 seconds at most, so that a checker that keeps what it evaluates needs little memory.
-/

namespace Cleap.Tests.REP185A

set_option Elab.async false
set_option maxRecDepth 100000

theorem ends_59 : ends 59 20 = true := by decide +kernel
theorem ends_79 : ends 79 12 = true := by decide +kernel
theorem ends_91 : ends 91 10 = true := by decide +kernel
theorem ends_101 : ends 101 27 = true := by decide +kernel
theorem ends_128 : ends 128 3 = true := by decide +kernel

end Cleap.Tests.REP185A
