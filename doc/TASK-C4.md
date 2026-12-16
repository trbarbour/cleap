# Task brief: step C4 (parallel search), first slice

16 December 2026 · Drafted by Claude for Timothy Barbour, from design advice by Fable (no escalation) · Follows `doc/DESIGN.md` D25, D33, L7; `doc/REVIEW-D23-25.md` question 7 (accepted by Tim on 16 December); `doc/REVIEW-39-53.md` §5

## Goal and scope

Parallel search per D25: fork at choice nodes, split the budget deterministically, merge the results as a bag, and test that the order in which workers finish is unobservable. This slice forks once, at one depth `d`, inside one round.

Out of scope: recursive forking and work stealing; parallel `searchRounds`; the first-answer query with cancellation (a separate `IO` API, D25); fairness under `fairStages`; any speed-up claim.

## Decisions

| # | Question | Decision |
| --- | --- | --- |
| Q1 | Where to fork | At depth `d`. The nodes above `d` are visited sequentially and cost one unit each; each node at depth `d` is a worker running the ordinary `bfs` from that node. |
| Q2 | Budget | What the prefix leaves is split into equal shares, the remainder to the first workers (`split`). A budget that doesn't cover the prefix gives the sequential round. |
| Q3 | Completion order | A `Schedule` is a function that permutes a list, with its proof. The theorems quantify over all schedules. |
| Q4 | Tasks | `parRoundTasks` runs each worker in `Task.spawn` and reads it with `Task.get`. The kernel's definition of tasks makes this the model (`parRoundTasks_eq`); that compiled tasks agree with it is the usual trust in the Lean runtime, not a new axiom. No `IO`. |
| Q5 | What agreement means | When neither the parallel round nor the sequential round at the same budget stops for budget: the same answers up to order, the same flags, the same node count. Without that premise only soundness is claimed: the even split can starve a branch. |

## Theorems and tests

| Id | Statement | Tests |
| --- | --- | --- |
| P1 | `split_length`, `split_sum`, `split_share_ge` | |
| P2 | `parSearchAt_schedule`, `parSearchAt_bag` | `all_orders` (24 orders), `reversed_eq` |
| P3 | `parRoundTasks_eq` | `tasks_eq` |
| P4 | `parRound_sound` | |
| P5 | `parSearchAt_agrees` (key lemma `bfs_trace`) | `all_orders` |
| P6 | `parSearchAt_bag_eq` | `rows_parallel` (REVIEW-39-53's five rows) |
| | Starvation | `starved` |
| | Negative control: a shared counter | `shared_counter_depends_on_order` |
