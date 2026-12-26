# Step CA21J: counting distinct visible tuples (26 December)

Source: `doc/TASK-AGDA-CA21.md`, CA21J (PR 724). Report `doc/reports/REPORT-CA21J.md`. Starting commit `c48309a1e6ad5744a1ea54d5d133a3edde6903cf`. New files only, under `agda/clients/CA21J/`, `agda/test/refused/CA21J/` and `agda/ca21j/`, and `agda/caf3/inventory/CA21J.tsv`. It imports landed modules only: CA13H, CA15B, CA15C, CA15D, CA18C, CA18H, CA19C, CA19D, CA20E and the shared core. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. A fixed projection to a visible tuple, also from CA20E's common bits | `Tuples.Selection`, `tuple-of`, `Exact.common-bit` | `shows-common`, `shared-others` |
| R2. A readout without duplicates | `tuples` | `distinct` |
| R3. A tuple is in it exactly if a tagged completion shows it, with a witness back | `witness`, `listed` | `exact`, `back-shows` |
| R4. Any number of selected bits | `Selection w j` for every j | The type of `exact` |
| R5. Private completions aren't enumerated | `any-left` uses CA20E's count | `Tuples` imports no readout |
| R6. The status is tracked separately | `tuples-now` returns an `Outcome` | `same-status`, `whole-at-cut`; `WholeAsFinal` refused |
| R7. Overlapping paths, private extensions, equal returns, a path that adds nothing | `Controls` | `shared-seen`, `nothing-new`; `Extensions` refused |
| R8. Adding the numbers of the tags fails | `by-each-path` | `added-up`, `not-sums`; `Added` refused |
| R9. What a cut allows one to conclude | Report, section 5 | `stays`, `final`, `not-for-good`; `CutAsWhole` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA21J/{Tuples,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA21J/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The bits are decided from outside (R2, R5).** The other way was a list for each path, joined with a test for repetition. It needs an equality test on tuples, and a proof that joining loses nothing. Here two tuples of the list differ because they were made with different bits.

**One question goes to all answers together (R2, R8).** So a tuple of several paths is found once, and no path is preferred. Its witness is on the first path that has one.

**Conditions are added to the answers, not to the caller's problem (R1).** The caller can't name a common bit. The answer's own conditions can.

**A count is used as the question (R5).** Only "none or some" is needed. The count is landed and proved, and a second solver would have to be proved.
