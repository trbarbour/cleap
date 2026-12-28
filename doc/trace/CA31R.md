# Step CA31R: solving in parts, with the smaller upper limit (28 December)

Source: `doc/TASK-AGDA-CA31.md`, CA31R (PR 1259), and Tim's request of 28 December, 03:28 UTC. Starting commit `067f8975fa1b3f043c7b0ded4667fcdcd6bac2c9`, which contains CA31D (PR 1263) and CA31E (PR 1266). Report `doc/reports/REPORT-CA31R.md`. New files only, under `agda/clients/CA31R/`, `agda/test/refused/CA31R/` and `agda/ca31r/`, with their lines in `agda/caf3/inventory/CA31R.tsv`. CA30R, CA31D, CA31E, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The tighter upper endpoint with resumable credit | `Client`, `Tight.bounds`, `one-each` | `union-around`, `union-within-CA31E`; `triangle`, `three-bits` |
| Nested intervals through replanning | `narrower` at each checkpoint, `planned` for each ledger | `nested`; `fresh-widens` and `never-widens`, refused `NewPlanOnly`; 8,197 families |
| Every split on the parity pair | `add-all` | `always-open` for all parts; all 2,048 divisions of 0 to 11 solves in `run.py` |
| Where additional triple solves cannot decide the union | `same-answers`, `same-limits` | `never-decided`, `no-rule`; refused `Decided`; `four-tell` |
| The same state and unused credit for any division | The whole `Account` | `parts-don't-matter`, `paid-and-left`; 49,182 clients with six divisions each |
| No paid repeat | `unasked` of CA31E | `paid-once` |
| A sound ledger, not only CA30R's | `Sound` of CA31D | `Right.Around.Good` |
| One triple for each block first (CA31D's advice) | `one-each`, `upper-first` | `one-for-each`, `one-by-one` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA31R/{Client,Splits,Tight,Right,Controls}` | Verified core | None |
| `clients/CA31R/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca31r/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA31R/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**A client for any ledger, questions and limits.** CA31E's has CA30R's limits built in. Rejected: a copy with the one line changed. The general one gives the theorem about two families that can't be told apart, because its type doesn't mention how a question is answered.

**A last source that is asked again, and no list of rounds for it.** Rejected: a number of rounds that is surely enough. It would need a proof that it is, and a client that keeps it. Since each round is waited for, no fuel is needed.

**One triple for each block at a time.** Rejected: CA31D's order, which settles one block before the next. A small part would then help the first blocks only. Also rejected: a list of all promising triples at once. The answer to a block's first triple often makes its second one worthless.

**The order of rounds is the caller's.** `three-first` can be compared with CA31E solve by solve, and `upper-first` can't. For blocks that share much it gives the upper limit much earlier.

**The comparison with CA31E goes side by side.** Both clients wait with the same question, or CA31E's is done, or the new one knows the number. Rejected: only the comparison of both limits for the same ledger. It says nothing about clients that stop at different times.

## Left open

When to stop although questions are left: for the ten bits the last 84 solves tell nothing. A question about four blocks at once.
