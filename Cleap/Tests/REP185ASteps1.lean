import Cleap.Tests.REP185ACheck

/-!
# Cleap.Tests.REP185ASteps1: the names and the steps of some states (step REP185A)

doc/trace/REP185A.md. Each proof takes the kernel about 20 seconds at most, so that a checker that keeps what it evaluates needs little memory.
-/

namespace Cleap.Tests.REP185A

set_option Elab.async false
set_option maxRecDepth 100000

theorem named_3 : named 3 = true := by decide +kernel
theorem moved_3 : movedTo 3 3 = true := by decide +kernel
theorem moved_3' : movedFrom 3 3 = true := by decide +kernel
theorem named_4 : named 4 = true := by decide +kernel
theorem moved_4 : movedFrom 4 0 = true := by decide +kernel
theorem fair_5 : ((List.range 8).map (· + 5)).all fair = true := by decide +kernel
theorem fair_13 : ((List.range 2).map (· + 13)).all fair = true := by decide +kernel

end Cleap.Tests.REP185A
