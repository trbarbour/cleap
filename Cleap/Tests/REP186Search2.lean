import Cleap.Tests.REP186Check

/-!
# Cleap.Tests.REP186Search2: the searches from number 86 on (step REP186)

doc/trace/REP186.md. Each proof takes the kernel about 20 seconds at most, so that a checker that keeps what it evaluates needs little memory.
-/

namespace Cleap.Tests.REP186

set_option Elab.async false
set_option maxRecDepth 100000

theorem ends_86 : ends 86 1 = true := by decide +kernel
theorem ends_87 : ends 87 8 = true := by decide +kernel
theorem ends_95 : ends 95 5 = true := by decide +kernel
theorem ends_100 : ends 100 3 = true := by decide +kernel
theorem ends_103 : ends 103 1 = true := by decide +kernel
theorem ends_104 : ends 104 1 = true := by decide +kernel
theorem ends_105 : ends 105 1 = true := by decide +kernel
theorem ends_106 : ends 106 1 = true := by decide +kernel
theorem ends_107 : ends 107 1 = true := by decide +kernel
theorem ends_108 : ends 108 1 = true := by decide +kernel
theorem ends_109 : ends 109 1 = true := by decide +kernel
theorem ends_110 : ends 110 5 = true := by decide +kernel

end Cleap.Tests.REP186
