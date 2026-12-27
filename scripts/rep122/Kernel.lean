import Cleap.Tests.REP122Small

/-!
# The kernel checks all small environments (step REP122)

Not a part of the build, since it takes some minutes. From the root of the repository: `lake build
Cleap.Tests.REP122Small`, then `lake env lean scripts/rep122/Kernel.lean`. Results in doc/reports/REPORT-REP122.md.
-/

open Cleap.Tests.REP122Small
open Cleap.Trace.Obs.FieldsEnv.Nine (More)

/-- **Each of the 1,161 environments is of a kind for which nine tests are proved to do.** -/
theorem covered : ∀ f ∈ list, More (env f) := fun f hf =>
  kind_more (Nat.le_of_lt_succ (of_decide_eq_true (List.all_eq_true.mp
    (show (list.all fun f => decide (kind f < 3)) = true by decide +kernel) f hf)))

/-- info: 'covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms covered
