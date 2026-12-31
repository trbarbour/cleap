# Step CA37K: remember useful upper-bound plans (31 December)

Source: `doc/TASK-AGDA-CA37.md`, CA37K (PR 1637), after a proposal in CA36K's report. Report `doc/reports/REPORT-CA37K.md`. Starting commit `d9903a84b871aaf2d4d1d959928b16f54725d6b1`. New files only, under `agda/clients/CA37K/`, `agda/test/refused/CA37K/` and `agda/ca37k/`, and `agda/caf3/inventory/CA37K.tsv`. The step imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. Keep the previous choice for each block, and evaluate it beside the new greedy one on the current ledger | `used`, `noted`, `again` | `SAFE`, `AS-GOOD`; `remembered`; the notes of each compiled look |
| R2. Compare with keeping only the best number | Letters `n` and `N` | `ALL-LOOKS`; `by-number`, `by-memory`; `NumberEnough` refused; `recorded.txt` |
| R3. The precise property for fixed pairs | Notes read side by side with the same names | `SAME-PAIRS`, `MEMORY-ENOUGH` |
| R4. What happens on a new pair, separately | Names are looked for in the new plan; the best number stays beside it | `new-pair`, `number-beside`, `NARROWS`, `NEVER-WIDER`; `AnyPair` refused |
| R5. 15 beside 15 to 16, and the missed look | CA36K's five blocks and histories | `client-alone`, `remembered`, `a-look-between`, `one-look` |
| R6. A choice that nobody observed can't be recalled | | `never-seen` in both modules; `NeverLooked` refused |
| R7. Batches and single payments on held-out families | `SCHEDULES` | `recorded.txt` |
| R8. Memory costs | One name and one mark for each earlier block that shares something | `entries` in `recorded.txt`; live data in `times.txt` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA37K/{Recall,Safe,Wider,Client,Right,Controls,Histories}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA37K/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings, `Agda.Builtin.Strict` |
| `ca37k/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA37K/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The choice that was used is noted, and not the last greedy one (R1, R3).** Then a good choice stays noted for as long as nothing beats it. With the last greedy one only, a choice would be lost after two looks.

**A note has a mark for each earlier block that shares something, also for those that weren't taken (R3, R8).** With only the taken names, the proof that the old choice is found again would need that no name comes twice in a plan. With the marks both lists are read side by side, and the proof is a plain induction. It costs more room, but the pairs' table is far larger.

**Names, and not places (R4).** A new pair can change the plan. A name can then be looked for, and a place would stand for another block.

**Safety is proved for any marks at all (R1, R4).** `SAFE` doesn't ask where a note comes from. So a wrong or old note can make a limit wider, but never false.

**The memory stands beside CA36K's client (R5, R7).** A new client with the memory in its state would read the limits once and not twice. But then its questions, its payments and all theorems about them would have to be done again for a study.

**The best number is kept as well (R2, R4).** With the same pairs it adds nothing, and that is proved. After a new pair it is needed.
