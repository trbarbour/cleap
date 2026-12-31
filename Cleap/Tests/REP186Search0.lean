import Cleap.Tests.REP186Check

/-!
# Cleap.Tests.REP186Search0: the searches from number 0 on (step REP186)

doc/trace/REP186.md. Each proof takes the kernel about 20 seconds at most, so that a checker that keeps what it evaluates needs little memory.
-/

namespace Cleap.Tests.REP186

set_option Elab.async false
set_option maxRecDepth 100000

theorem ends_0 : ends 0 8 = true := by decide +kernel
theorem ends_8 : ends 8 8 = true := by decide +kernel
theorem ends_16 : ends 16 8 = true := by decide +kernel
theorem ends_24 : ends 24 8 = true := by decide +kernel
theorem ends_32 : ends 32 8 = true := by decide +kernel
theorem ends_40 : ends 40 8 = true := by decide +kernel
theorem ends_48 : ends 48 3 = true := by decide +kernel
theorem ends_51 : ends 51 2 = true := by decide +kernel
theorem ends_53 : ends 53 2 = true := by decide +kernel
theorem ends_55 : ends 55 2 = true := by decide +kernel
theorem ends_57 : ends 57 2 = true := by decide +kernel
theorem ends_59 : ends 59 1 = true := by decide +kernel
theorem ends_60 : ends 60 1 = true := by decide +kernel
theorem ends_61 : ends 61 1 = true := by decide +kernel
theorem ends_62 : ends 62 1 = true := by decide +kernel
theorem ends_63 : ends 63 1 = true := by decide +kernel
theorem ends_64 : ends 64 1 = true := by decide +kernel
theorem ends_65 : ends 65 1 = true := by decide +kernel
theorem ends_66 : ends 66 1 = true := by decide +kernel
theorem ends_67 : ends 67 1 = true := by decide +kernel
theorem ends_68 : ends 68 1 = true := by decide +kernel
theorem ends_69 : ends 69 1 = true := by decide +kernel

end Cleap.Tests.REP186
