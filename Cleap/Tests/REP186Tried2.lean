import Cleap.Tests.REP186Check

/-!
# Cleap.Tests.REP186Tried2: a lesson for each choice of faces, without a face for field 3 (step REP186)

doc/trace/REP186.md. Each proof has some of the 87 faces for the first field, and takes the kernel about 20 seconds at most.
-/

namespace Cleap.Tests.REP186

set_option Elab.async false
set_option maxRecDepth 100000

theorem tried_3_0 : triedPart 3 0 [6, 1, 2, 4, 5] (lessons.map ready) 0 15 = true := by decide +kernel
theorem tried_3_15 : triedPart 3 0 [6, 1, 2, 4, 5] (lessons.map ready) 15 15 = true := by decide +kernel
theorem tried_3_30 : triedPart 3 0 [6, 1, 2, 4, 5] (lessons.map ready) 30 15 = true := by decide +kernel
theorem tried_3_45 : triedPart 3 0 [6, 1, 2, 4, 5] (lessons.map ready) 45 15 = true := by decide +kernel
theorem tried_3_60 : triedPart 3 0 [6, 1, 2, 4, 5] (lessons.map ready) 60 15 = true := by decide +kernel
theorem tried_3_75 : triedPart 3 0 [6, 1, 2, 4, 5] (lessons.map ready) 75 15 = true := by decide +kernel

end Cleap.Tests.REP186
