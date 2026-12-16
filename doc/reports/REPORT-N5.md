# Report: step N5 (parallel rounds with bounded tasks)

16 December 2026 · plan: Fable's design review after step C3d, slice N5, on the cost finding for #60 in `doc/REVIEW-55-61.md` (there is no TASK brief; this report records the plan) · design: `doc/DESIGN.md` D25 · code: `KicsLean/ParallelTasks.lean` (new) · tests: `Cleap/Tests/ParallelTasks.lean` (new) · trace: `doc/TRACE.md` §36

> **A parallel round starts at most `k` tasks, and none for a node with no budget.** `parRoundTasks` (step C4) started one task per frontier node, even when the prefix had used the whole budget. `parRoundChunked` cuts the workers into at most `max k 1` contiguous chunks, starts one task per chunk that has a worker with budget left, and runs the others inline. It is the model `parRound` (`parRoundChunked_eq`), so every theorem about the model, `parSearchAt_agrees` included, holds of it unchanged.

Every theorem depends on at most `propext` and `Quot.sound`, and the axioms are pinned.

## 1. What was built

| Item | Theorem or test | Axioms |
| --- | --- | --- |
| Contiguous chunks of the workers, sized by `split` | `cut`, `chunksOf`, `flatten_chunksOf` | |
| The chunked round; tasks all started before any is awaited | `parRoundChunked`, `chunkTask` | |
| The chunked round is the model | `parRoundChunked_eq` | pQ |
| At most `max k 1` tasks | `taskCount_le` | pQ |
| No budget left after the prefix, no task | `taskCount_zero` | pQ |
| Agreement with the sequential round, as for the model | `parSearchAtChunked_agrees` | pQ |
| A wide frontier exactly at budget exhaustion: 4 zero-share workers, no task, the budget-cut flag kept | `exhausted` | |
| Task counts bounded: 2, 4, 8, 3 | `bounded` | |
| The model's rows, both completion orders, the lopsided tree; a `#guard` with real tasks | `chunked_rows` | |

pQ = `[propext, Quot.sound]`.

## 2. Notes

- The finding also noted that the prefix is probed twice (once by `prefixUpTo` to build the frontier, once by `recordAll`) and that a refused prefix restarts sequentially. The chunked round keeps the model's prefix, so it keeps that cost; removing it means changing the model and re-proving `parRound_agrees`, which this slice does not do. No worker spends any of the prefix's allocation: each worker's share is what is left after the prefix (`workersOf fr (budget - pre.length)`), as before.
- No speed claim is made: the theorems are about results and the number of tasks started.

## 3. Open

- One probe per prefix node (see above).
- The same bound for the pruned parallel rounds of step C3c (`parPTasks`).
