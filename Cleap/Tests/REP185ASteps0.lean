import Cleap.Tests.REP185ACheck

/-!
# Cleap.Tests.REP185ASteps0: the names and the steps of some states (step REP185A)

doc/trace/REP185A.md. Each proof takes the kernel about 20 seconds at most, so that a checker that keeps what it evaluates needs little memory.
-/

namespace Cleap.Tests.REP185A

set_option Elab.async false
set_option maxRecDepth 100000

theorem fair_0 : ((List.range 2).map (· + 0)).all fair = true := by decide +kernel
theorem named_2 : named 2 = true := by decide +kernel
theorem moved_2 : movedTo 2 1 = true := by decide +kernel
theorem moved_2' : movedFrom 2 1 = true := by decide +kernel
theorem fair_18 : ((List.range 6).map (· + 18)).all fair = true := by decide +kernel

end Cleap.Tests.REP185A
