import Cleap.Tests.REP176Case3

/-!
# Cleap.Tests.REP176Region: the lower bound for the region (step REP176)

doc/TASK-LEAN-AFTER-1440.md; results in doc/reports/REPORT-REP176.md. From `scripts/rep176/cross.py`; nothing relies on how the cases were found.
-/

namespace Cleap.Tests.REP176

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights Reuse REP163

set_option Elab.async false
set_option maxRecDepth 100000
attribute [-instance] Fin.instLinearOrderPackage

/-- **A full list with the tails `frozen` has 1984 tails or more.** In each case these weights show it. -/
theorem cross {ws : List (List (Fin 7))} (h : Full ws) (kept : ∀ w ∈ frozen, w ∈ ws) : 1984 ≤ ws.length := by
  by_cases h53126 : ([4, 2, 0, 1, 5] : List (Fin 7)) ∈ ws
  · by_cases h427653 : ([3, 1, 6, 5, 4, 2] : List (Fin 7)) ∈ ws
    · by_cases h5423 : ([4, 3, 1, 2] : List (Fin 7)) ∈ ws
      · exact Case0.least h kept (all_cons h53126 (all_cons h427653 (all_cons h5423 all_nil))) all_nil
      · exact Case1.least h kept (all_cons h53126 (all_cons h427653 all_nil)) (all_cons h5423 all_nil)
    · exact Case2.least h kept (all_cons h53126 all_nil) (all_cons h427653 all_nil)
  · exact Case3.least h kept all_nil (all_cons h53126 all_nil)

end Cleap.Tests.REP176
