import Cleap.Tests.REP186Check

/-!
# Cleap.Tests.REP186Tried1: a lesson for each choice of faces, without a face for field 1 or 2 (step REP186)

doc/trace/REP186.md. Each proof has some of the 87 faces for the first field, and takes the kernel about 20 seconds at most.
-/

namespace Cleap.Tests.REP186

set_option Elab.async false
set_option maxRecDepth 100000

theorem tried_1_0 : triedPart 1 0 [6, 3, 5, 2, 4] (lessons.map ready) 0 22 = true := by decide +kernel
theorem tried_1_22 : triedPart 1 0 [6, 3, 5, 2, 4] (lessons.map ready) 22 22 = true := by decide +kernel
theorem tried_1_44 : triedPart 1 0 [6, 3, 5, 2, 4] (lessons.map ready) 44 22 = true := by decide +kernel
theorem tried_1_66 : triedPart 1 0 [6, 3, 5, 2, 4] (lessons.map ready) 66 22 = true := by decide +kernel

theorem tried_2_0 : triedPart 2 0 [6, 3, 1, 4, 5] (lessons.map ready) 0 18 = true := by decide +kernel
theorem tried_2_18 : triedPart 2 0 [6, 3, 1, 4, 5] (lessons.map ready) 18 18 = true := by decide +kernel
theorem tried_2_36 : triedPart 2 0 [6, 3, 1, 4, 5] (lessons.map ready) 36 18 = true := by decide +kernel
theorem tried_2_54 : triedPart 2 0 [6, 3, 1, 4, 5] (lessons.map ready) 54 18 = true := by decide +kernel
theorem tried_2_72 : triedPart 2 0 [6, 3, 1, 4, 5] (lessons.map ready) 72 18 = true := by decide +kernel

end Cleap.Tests.REP186
