# Step CA23F: bounds on wins from one question per block (26 December)

Source: `doc/TASK-AGDA-CA23.md`, CA23F (PR 813). Report `doc/reports/REPORT-CA23F.md`. Starting commit `ebae456899639f7dd39a180768dd92b1036548c9`. New files only, under `agda/clients/CA23F/`, `agda/test/refused/CA23F/` and `agda/ca23f/`, and `agda/caf3/inventory/CA23F.tsv`. It imports landed modules only: CA12D, CA14C, CA18D, CA19B, CA20C, CA20D, CA21E, `Asking` and the shared core. Those, `check.sh`, CI and the pin are unchanged. CA22D and CA22I are not imported.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. On CA20D's actual account | `Interval.tagged` | `Sound.actual` |
| R2. One feasibility check for each reached unpaid block, no paid prefix expanded | `if-some`, `asked` | `few-questions`, `wide-questions`; `run.py`: one solver start, no draw of the search |
| R3. Soundness under coverage | `Truth.final` | `by-blocks-final`, `in-interval`; `uncovered` without it |
| R4. A separate status | `Report` | `same-state`; `not-closed-is-done`, `ClosedIsDone` refused |
| R5. Nesting under more fuel | | `nested`, `settled` |
| R6. Always possible, impossible and two-winner blocks | `Controls` | `always-bounds`, `never-bounds`, `two-winners`; `SomeIsAll` refused |
| R7. A feasible block with an infeasible prefix | | `feasible-block`, `prefixes`, `prefix-counts`; `OnePerPrefix` refused |
| R8. Solver starts, rows and time against finishing | `Program`, `run.py` | `recorded.txt`, `times.txt`, `raw.csv` |
| R9. Assignments, not answers | `per-row` | `block-count`; `AnswersAsWinners` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA23F/{Numbers,Interval,Truth,Sound,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA23F/Program` | Executable support | The core's | Characters and strings |
| `ca23f/Main` | Driver, with input and output as its only postulate | `--cubical-compatible` | Input and output |
| `test/refused/CA23F/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**A weight beside each item (R1).** CA20D's finished items keep answers only. Changing them would change a landed module. Counting answers instead of assignments would need no weight, and would be another number than the brief's.

**The lower number of a possible block is one solution's weight, not 0 (R2).** The question has found a solution already. The brief's prefix control shows why it is one for the block and not one for each prefix.

**The final number is proved through CA21E at enough fuel (R3).** Its theorem connects a count over ends with the table. The fuel is the tree's height, so it isn't a hypothesis.

**Nesting is proved for the numbers of any plan and any decisions (R5).** The bound for a stopped split needs the numbers of its sides at every fuel, so the statement is for all of them at once (`narrows`, `capped`).
