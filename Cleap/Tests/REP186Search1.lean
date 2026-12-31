import Cleap.Tests.REP186Check

/-!
# Cleap.Tests.REP186Search1: the searches from number 70 on (step REP186)

doc/trace/REP186.md. Each proof takes the kernel about 20 seconds at most, so that a checker that keeps what it evaluates needs little memory.
-/

namespace Cleap.Tests.REP186

set_option Elab.async false
set_option maxRecDepth 100000

theorem ends_70 : ends 70 1 = true := by decide +kernel
theorem ends_71 : ends 71 2 = true := by decide +kernel
theorem ends_73 : ends 73 2 = true := by decide +kernel
theorem ends_75 : ends 75 1 = true := by decide +kernel
theorem ends_76 : ends 76 1 = true := by decide +kernel
theorem ends_77 : ends 77 1 = true := by decide +kernel
theorem ends_78 : ends 78 2 = true := by decide +kernel
theorem ends_80 : ends 80 2 = true := by decide +kernel
theorem ends_82 : ends 82 1 = true := by decide +kernel
theorem ends_83 : ends 83 1 = true := by decide +kernel
theorem ends_84 : ends 84 1 = true := by decide +kernel
theorem ends_85 : ends 85 1 = true := by decide +kernel

end Cleap.Tests.REP186
