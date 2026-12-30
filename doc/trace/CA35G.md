# Step CA35G: a lower limit that rises triple by triple (30 December)

Source: `doc/TASK-AGDA-CA35.md`, CA35G (PR 1507). Report `doc/reports/REPORT-CA35G.md`. Starting commit `7e6261fac493e606c37f0c6597398a549b8a5fa4`. New files only, under `agda/clients/CA35G/`, `agda/test/refused/CA35G/` and `agda/ca35g/`, and `agda/caf3/inventory/CA35G.tsv`. The step imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. A lazy refinement of CA34G's lower limit | `State`, `refine` | `ALL-DONE`; engines `t`, `B` |
| R2. An explicit triple budget | The number that `refine` takes, `spent` | `CHARGE`, `within-budget`; `recorded.txt`: as many blocks solved as are paid for |
| R3. First the shared lower and the certified upper limits of each term | `opened`, `top` | `OPENED`, `TOP`, `CERTIFIED` |
| R4. The better lower limit in each term at each step | `bottom` | `MONOTONE`; `never-falls`; `WorseReplaces` refused |
| R5. Enclosure | `now` | `ENCLOSES`, for every budget |
| R6. No duplicate charge for a shared triple | `sorted`, `marks`, `collected` | `ONLY-ONCE`; `one-for-all`; `SharedPaidTwice` refused; 4,033 compiled families |
| R7. Deterministic split grants | `refine` is a function of the state and the number | `SPLIT`; `in-parts` |
| R8. Cases where separate lower limits are worse | CA34G's six blocks | `never-falls`; 16 compiled families |
| R9. Solves and live storage against all at once | Engines `B`, `L`, and CA34G's `b`, `c` | `recorded.txt`, `times.txt` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA35G/{Refining,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA35G/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings, `Agda.Builtin.Strict` |
| `ca35g/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA35G/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The unit of the budget is one triple (R2).** A whole forest at once is simpler, but then the cost of a step depends on the blocks, and half a forest gives nothing. A limit with some triples missing is a limit as well, since a missing one counts as 0.

**An agenda, and no table of solved triples (R6, R9).** It says beforehand which forests ask for a triple, so its masses can be added to all sums at once and then forgotten. With a table they would have to stay until the last forest has read them.

**A table finds the uses of a triple, the forests give the order (R6, R9).** The first version searched the agenda as a list. That took 1.7 million comparisons for 30 blocks, more time than all solves together. The table changes 60,598 places instead. Reading the agenda off the table, place by place, would be simpler still. But then the limit rises later: in a trial with 30 blocks the last rise came after 554 further triples, and after 394 in the order of the forests. So the forests are walked once more, and each triple is taken out of the table when it comes for the first time.

**The two sums are kept, and not only the better limit (R4).** The better limit is worked out from both when it is read. Since the sums only grow, it never falls, and no step has to compare it with the one before.

**`ENCLOSES` follows from CA34G's (R5).** The lower limit rises to CA34G's best one, and the upper one stays. So no sum over tuples is taken again.

**Triples in the order of the forests (R7).** First the shared forest's, then what the first term asks for besides, and so on. A term's limit is seldom better before most of its own triples are there, so it is better to finish one term than to begin all.

**The shared limit is not taken from the budget (R3).** `opened` pays for it and says how much in `spent`. A caller who wants to pay for that too can start from `begun`.
