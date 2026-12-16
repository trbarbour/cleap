import Cleap.Tests.Parallel
import KicsLean.ParallelTasks

/-!
# Tests of parallel rounds with bounded tasks (step N5)

`doc/reports/REPORT-N5.md`. The three-level coin tree `t3` of `Cleap/Tests/Parallel.lean`
forked at depth 2 has a prefix of 3 nodes and a frontier of 4 (8 at depth 3).

* **A wide frontier exactly at budget exhaustion** (budget 3 = the prefix): `parRoundTasks`
  starts one task per frontier node (4), each with no budget; the chunked round starts none,
  and keeps the budget-cut flag and the model's result.
* **The task count is bounded** by the chunk bound, whatever the frontier's width.
* The chunked round equals the model on every row of `Parallel.lean` (also by
  `parRoundChunked_eq`, for all inputs).
-/

namespace Cleap.Tests.Parallel

open KicsLean (taskCount parRoundChunked prefixNodes levels workersOf Schedule parRound)

/-- The prefix and frontier of `t3` at depth 2. -/
theorem t3_shape : (prefixNodes t3 2).length = 3 ∧ (levels t3 2).length = 4 ∧
    (levels t3 3).length = 8 := by
  decide +kernel

/-- **Exactly at budget exhaustion.** The unbounded version would start 4 tasks with a zero
share each; the chunked round starts none, still reports the budget cut, and is the model. -/
theorem exhausted :
    (workersOf (levels t3 2) (3 - (prefixNodes t3 2).length)).length = 4 ∧
    taskCount t3 2 3 8 = 0 ∧
    (parRoundChunked t3 2 3 8 Schedule.inOrder).flags.budgetCut = true ∧
    summary (parRoundChunked t3 2 3 8 Schedule.inOrder) =
      summary (parRound t3 2 3 Schedule.inOrder) := by
  decide +kernel

/-- **Bounded**: 4 live workers in 2 tasks, 8 in 8 with a bound of 8, 4 with a bound of 8. -/
theorem bounded :
    taskCount t3 2 100 2 = 2 ∧ taskCount t3 2 100 8 = 4 ∧ taskCount t3 3 100 8 = 8 ∧
    taskCount t3 3 100 3 = 3 := by
  decide +kernel

/-- The chunked rounds give the model's results, in both completion orders. -/
theorem chunked_rows :
    summary (parRoundChunked t3 2 100 2 Schedule.inOrder) =
      summary (parRound t3 2 100 Schedule.inOrder) ∧
    summary (parRoundChunked t3 3 100 3 Schedule.reversed) =
      summary (parRound t3 3 100 Schedule.reversed) ∧
    summary (parRoundChunked tl 1 9 1 Schedule.inOrder) =
      summary (parRound tl 1 9 Schedule.inOrder) := by
  decide +kernel

-- `#guard` runs real tasks, and gives the model's answer.
#guard summary (parRoundChunked t3 3 100 3 Schedule.inOrder) =
  summary (parRound t3 3 100 Schedule.inOrder)

end Cleap.Tests.Parallel
