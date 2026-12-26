# Step CA26B: a known "exhausted" can get lost (26 December)

Source: `doc/TASK-AGDA-CA26.md`, CA26B (PR 975). Starting commit `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b`. Report `doc/reports/REPORT-CA26B.md`. New files only, under `agda/clients/CA26B/`, `agda/test/refused/CA26B/` and `agda/ca26b/`, with their lines in `agda/caf3/inventory/CA26B.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A checked example where CA19F knows exhausted and the shorter solver loses it | `Controls.smallest`, `budget-two`, `budget-three` | Agda, by `refl` |
| `x + x = 0`, an unused earlier draw, a repeated key, budget and fuel 1 | `Queries.nested`, `smallest` | The same |
| Vary the draw shapes, the budget and the order independently | `other-shapes`, `other-budgets`, `other-order`; the grid of `run.py` | Agda; `run.py` |
| A sufficient condition excluding the loss | `Right.OneWay`, `never-lost` | Agda; refused `NoSuchWay` |
| A passing neighbour | `smallest-neighbours`, `enough-fuel` | Agda |
| Agreement on settlement | `smallest`, `they-end` | Agda; `run.py` |
| Keep the search script and the smallest reproducer | `run.py search`; `Queries.nested` | `recorded.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA26B/{Right,Queries,Controls}` | Verified core | None |
| `clients/CA26B/Program` | Executable support | `Char`, `String` for requests |
| `ca26b/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA26B/*` | Refused | None |

## Decisions, and what was rejected

**The condition is about a way through the tree** and not about the shapes of the draws. A condition such as "each number is a chain of choices" would be easier to see, but numbers can share keys, and then a chain isn't enough.

**The queries for budgets 2 and 3 were derived, not found.** A random search over small guards finds losses for a budget of 1 only. The planning round concluded from such a search that larger budgets and the sum's keys are safe. Both are wrong.

**One query serves two budgets**, with three places of a parameter. Another query for each budget would have had more places and fewer choices.

## Left open

That there is a losing query for every budget, as a theorem. The condition for draws of the form `upTo`, for all arguments.
