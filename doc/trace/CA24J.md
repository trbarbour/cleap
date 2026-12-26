# Step CA24J: free blocks count exactly (26 December)

Source: `doc/TASK-AGDA-CA24.md`, CA24J (PR 866). Report `doc/reports/REPORT-CA24J.md`. Starting commit `01be3ec847ba15075c2f918e327ed5881e20bc81`. New files only, under `agda/clients/CA24J/`, `agda/test/refused/CA24J/` and `agda/ca24j/`, and `agda/caf3/inventory/CA24J.tsv`. It imports landed modules only: CA14C, CA18D, CA19B, CA20C, CA20D, CA22I and the shared core. Those, `check.sh`, CI and the pin are unchanged. Nothing comes from CA23F.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. Stopped blocks whose guards restrict nothing are recognised | `Count.free` | `free-sound`, `free-complete`; `all-small`; `FeasibleAsFree` refused |
| R2. When all remaining assignments win, under coverage and initial decisions | `free-wins`, `wins-free` | `preset`; `unnamed`; `DecisionForgotten` refused |
| R3. Combined with conservative bounds on other items: soundness and refinement | `Count.interval` | `sound`, `refines`, `sharper`; `uncovered` |
| R4. The status is unchanged | `interval` reads CA20D's `account` | `not-settles-status`; `ClosedAsDone` refused |
| R5. Repeated draws, a preset conflict, a stopped split, an unconstrained block with many paid prefixes | The controls | `repeated`, `preset`, `stopped-split`, `paid-prefixes`; `SplitLookedInto` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA24J/{Count,Rows,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA24J/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The store is asked for a row that fails a guard (R1).** A test on the form of the guards would miss `first ≐ second` at a repeated key and guards that earlier decisions settle. Counting the rows that pass would list them.

**One question for each guard (R1).** The opposite of a conjunction is a disjunction, which CA13H's language doesn't have.

**Finished blocks are counted along the search's ends (R3).** The store's count needs a theorem that is in the pending step CA23F only.

**A stopped split isn't looked into (R3).** The work would no longer be bounded by the fuel.
