# Step CA38G: direct counting pays for no choice of blocks twice (1 January)

Source: `doc/TASK-AGDA-CA38.md`, CA38G (PR 1701). Report `doc/reports/REPORT-CA38G.md`. Starting commit `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3`. New files only, under `agda/clients/CA38G/`, `agda/test/refused/CA38G/` and `agda/ca38g/`, and `agda/caf3/inventory/CA38G.tsv`. The step imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. Work is named by subsets of the original occurrences, not by packed blocks | `Choice`, `named` | `paid-numbers`, `named-bare`; `equal-log` |
| R2. The theorems are about the landed walk | `Tagged`, the landed walk for tagged members | `bare-step`, `bare-go`, `turns-pay` |
| R3. A paid subset can't recur | `Future` | `stepped`, `paid-once`; 11,500 compiled families |
| R4. Across suspended inner unions | `Fits` for `within` | `stepped`, `leaves-fits` |
| R5. Across split budgets | `log-in-parts` | `turns-pay`, `as-one` |
| R6. Failed joins and coverage | Every case of `after-meet` | `apart-log`; `recorded.txt` |
| R7. Repeated equal blocks | One place for each block | `equal-log`; `EqualIsOne` refused |
| R8. Whether divided credit pays at most one combined turn | `as-one` | `never-dearer`, `turns-not-dearer`, `same-or-met`, `turns-not-wider` |
| R9. Apart from the equality for `go` | `go-in-parts` | Section 4 of the report; `TurnsPayAll` refused |
| R10. The three-block early closure | `early` | `early-log`, `early-turns` |
| R11. A prior ledger's work isn't taken as free | `paid-log` has no argument for limits | `known-before`; `KnownIsFree` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA38G/{Labels,Steps,Labelled,Unique,Meaning,Turns,OfBlocks,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA38G/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings, `Agda.Builtin.Strict` |
| `ca38g/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA38G/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**Tags on the members, and the walk unchanged (R1, R2).** CA37G's walk takes any members and any solve. So it also takes pairs of a block and a tag. A second walk with a list of payments would need a proof that it does the same, and the list itself would have to be threaded through.

**Bits and not a list of numbers (R1).** Two lists of numbers can name one subset. With bits, a difference is a place, which is also what the proof produces.

**A tag has an own block beside the subset (R3).** It could be found from the subset and the union around it. To carry it makes each case of the proof a question about one bit. The program that runs has neither.

**A description of the future, and not of the past (R3, R4).** The past would have to be compared with each new solve. The future of unfinished work follows its shape, so an inner union needs no special case.

**CA37G's laws are used again for the meaning (R1).** The law for a tagged member has one more part: it shows what all blocks of its choice show. Then the landed `step-holds` carries this through all work, and only the solve itself needed a proof.

**Turns are compared by one budget that does the same (R8).** `as-one` gives a budget that is at most the whole credit. Payments, empty solves and the list follow from it at once.
