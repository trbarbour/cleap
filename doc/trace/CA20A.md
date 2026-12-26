# Step CA20A: compose the fast payment outcome (26 December)

Source: `doc/TASK-AGDA-CA20.md`, CA20A (PR 691). Starting commit `790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54`. Report `doc/reports/REPORT-CA20A.md`. New files only, under `agda/clients/CA20A/`, `agda/test/refused/CA20A/` and `agda/ca20a/`, with their lines in `agda/caf3/inventory/CA20A.tsv`. CA11H, CA15E, CA18B, CA19G, CA19H, the runtime, the generator, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA19G's indexed walk with ranges off | `Client.fast` calls `asked true false` | GHC's counters: the nodes of one walk, and no call of CA15E's search |
| CA19H's status rule | `Client.fast` calls `rule` | The same |
| Answers before any generic settlement | `Client.payments` drops the settled status unevaluated | 0 calls of `settled-by`, `opens` and the reference |
| Ordered outcome equality with CA11H's generated result, for all targets, bounds, fuels and budgets | `Right.fast-right` | Agda; 37,913 compiled requests against CA11H's account |
| Both fields force neither settlement nor the reference | `run.py`, `counted` | Exact counts for 11 payments, with the status and for the status alone |
| The actual compiled entry point, with inner walk counts | `Program.program`, called by `ca20a/Main` | The same functions are counted and timed |
| Compare reference, both settlements of CA19G, CA19H's direct client and the composition | `run.py measure` | `raw.csv`, report section 4 |
| Targets 120, 240, 241 with bounds 120 and 60, fuel 90 and 180; weak guard, zero, small losing case | `TIMED` in `run.py` | The same |
| Charge setup and collection | Own time and collections of the whole request; `no fuel` and `no coins` show the setup | Report sections 4 and 5 |
| A deliberately forced second walk | `reference-first`, `settlement-first`, `walk-again` | Equal by theorem, told apart by the counts; two of them timed |
| Recommendation by workload, no automatic threshold | Report, section 7 | |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA20A/{Client,Right,Controls}` | Verified core | None |
| `clients/CA20A/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings |
| `ca20a/Main` | Outside both, input and output | Its postulate `each-line` |
| `test/refused/CA20A/*` | Refused | None |

## Decisions, and what was rejected

**The result is CA19G's data type and not the runtime's record.** Agda unfolds functions that return records, and the compiled program then repeats the search for each field (CA19H, CA19K). With a data type both parts come from one walk, without a repair of anything landed.

**The status is not read from the walk.** The walk doesn't know whether a skipped subtree would have been cut. `Controls.skipped-unseen` and the refused `WalkedStatus` show it.

**The controls are equal to the client by theorem.** So only counts can notice them. A control with another result would show nothing about work.

**The driver prints line by line.** A first version joined all answers into one text. That cost more than the smallest requests.

**CA15E's `visit` was not repaired.** CA20H does that. The client doesn't use `visit`, so its counts don't depend on it.

## Left open

The same composition for the query with the fee, which is CA20M. A rule for when a guard is tight enough to be worth pruning.
