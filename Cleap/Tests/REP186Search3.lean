import Cleap.Tests.REP186Check

/-!
# Cleap.Tests.REP186Search3: the searches from number 115 on (step REP186)

doc/trace/REP186.md. Each proof takes the kernel about 20 seconds at most, so that a checker that keeps what it evaluates needs little memory.
-/

namespace Cleap.Tests.REP186

set_option Elab.async false
set_option maxRecDepth 100000

theorem ends_115 : ends 115 8 = true := by decide +kernel
theorem ends_123 : ends 123 5 = true := by decide +kernel
theorem ends_128 : ends 128 4 = true := by decide +kernel
theorem ends_132 : ends 132 3 = true := by decide +kernel
theorem ends_135 : ends 135 3 = true := by decide +kernel
theorem ends_138 : ends 138 2 = true := by decide +kernel
theorem ends_140 : ends 140 2 = true := by decide +kernel
theorem ends_142 : ends 142 2 = true := by decide +kernel
theorem ends_144 : ends 144 2 = true := by decide +kernel
theorem ends_146 : ends 146 2 = true := by decide +kernel
theorem ends_148 : ends 148 1 = true := by decide +kernel
theorem ends_149 : ends 149 1 = true := by decide +kernel
theorem ends_150 : ends 150 1 = true := by decide +kernel
theorem ends_151 : ends 151 1 = true := by decide +kernel
theorem ends_152 : ends 152 1 = true := by decide +kernel
theorem ends_153 : ends 153 1 = true := by decide +kernel

end Cleap.Tests.REP186
