import Cleap.Tests.REP186Check

/-!
# Cleap.Tests.REP186Tried0: a lesson for each choice of faces, without a face for field 0 (step REP186)

doc/trace/REP186.md. Each proof has some of the 87 faces for the first field, and takes the kernel about 20 seconds at most.
-/

namespace Cleap.Tests.REP186

set_option Elab.async false
set_option maxRecDepth 100000

theorem tried_0_0 : triedPart 0 1 [6, 3, 5, 4, 2] (lessons.map ready) 0 10 = true := by decide +kernel
theorem tried_0_10 : triedPart 0 1 [6, 3, 5, 4, 2] (lessons.map ready) 10 10 = true := by decide +kernel
theorem tried_0_20 : triedPart 0 1 [6, 3, 5, 4, 2] (lessons.map ready) 20 10 = true := by decide +kernel
theorem tried_0_30 : triedPart 0 1 [6, 3, 5, 4, 2] (lessons.map ready) 30 10 = true := by decide +kernel
theorem tried_0_40 : triedPart 0 1 [6, 3, 5, 4, 2] (lessons.map ready) 40 10 = true := by decide +kernel
theorem tried_0_50 : triedPart 0 1 [6, 3, 5, 4, 2] (lessons.map ready) 50 10 = true := by decide +kernel
theorem tried_0_60 : triedPart 0 1 [6, 3, 5, 4, 2] (lessons.map ready) 60 10 = true := by decide +kernel
theorem tried_0_70 : triedPart 0 1 [6, 3, 5, 4, 2] (lessons.map ready) 70 10 = true := by decide +kernel
theorem tried_0_80 : triedPart 0 1 [6, 3, 5, 4, 2] (lessons.map ready) 80 10 = true := by decide +kernel

end Cleap.Tests.REP186
