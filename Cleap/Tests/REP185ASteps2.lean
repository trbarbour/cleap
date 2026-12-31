import Cleap.Tests.REP185ACheck

/-!
# Cleap.Tests.REP185ASteps2: the names and the steps of some states (step REP185A)

doc/trace/REP185A.md. Each proof takes the kernel about 20 seconds at most, so that a checker that keeps what it evaluates needs little memory.
-/

namespace Cleap.Tests.REP185A

set_option Elab.async false
set_option maxRecDepth 100000

theorem fair_15 : ((List.range 3).map (· + 15)).all fair = true := by decide +kernel
theorem fair_24 : ((List.range 10).map (· + 24)).all fair = true := by decide +kernel
theorem fair_34 : ((List.range 11).map (· + 34)).all fair = true := by decide +kernel
theorem fair_45 : ((List.range 1).map (· + 45)).all fair = true := by decide +kernel
theorem fair_46 : ((List.range 26).map (· + 46)).all fair = true := by decide +kernel
theorem fair_72 : ((List.range 25).map (· + 72)).all fair = true := by decide +kernel
theorem fair_97 : ((List.range 60).map (· + 97)).all fair = true := by decide +kernel
theorem fair_157 : ((List.range 33).map (· + 157)).all fair = true := by decide +kernel

end Cleap.Tests.REP185A
