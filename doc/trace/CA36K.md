# Step CA36K: why the interval can end wider (30 December)

Source: `doc/TASK-AGDA-CA36.md`, CA36K (PR 1571), and Tim's request of 30 December, 19:38 UTC. Base `001d878051e87f7514eb0b44309bd2989dde4260`. Report `doc/reports/REPORT-CA36K.md`. New files only, under `agda/clients/CA36K/`, `agda/test/refused/CA36K/` and `agda/ca36k/`, with their lines in `agda/caf3/inventory/CA36K.tsv`. CA35K, CA34S, CA32D, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Minimise a history that ends wider though answers are kept under all orders | `Controls.five-blocks`, `Histories.one-from-the-queue` | `refl`; refused `OneAnswerMore` |
| Record the plan, credit, payments and first divergent choice | Report, section 2; `Program`, engine `t` | `run.py`, `modelled` and `explained` |
| Compare fixed total credit and enough credit for both | `run.py`, `half` and `enough` | `recorded.txt` |
| A sufficient condition for inclusion | `Inside.LOWER`, `UPPER`, `INSIDE`; `Right.INCLUDED` | Accepted |
| Or its failure | `Controls.gets-worse`, `not-steady` | `refl`; refused `NotSteady` |
| Pairs first; looks after 1, 2 and 4 payments and a full round | `Batches.batch`, a kind of move | `run.py`, comparison, counts and times; `a-look-between`, `one-look`; refused `LookLater` |
| No duplicate payment, verified separately | `Paid.PAID-ONCE`, `Right.NO-REPEAT` | `run.py`, `followed`; `three-times`; refused `PaidAgain` |
| Costly closed proofs in leaf modules | `Histories`, imported by no module of the core | In `roots.txt` and the inventory; planted faults |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA36K/{Batches,Paid,Inside,Right,Controls,Histories}` | Verified core | None |
| `clients/CA36K/Program` | Executable support | Char, String |
| `ca36k/Main.agda` | Outside both classes: input and output | IO |
| `test/refused/CA36K/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**A group is a third kind of move beside CA35K's turns.** Its payments are looked at one by one with the ledger of the moment, and only the look at the limits is put off. Rejected: a changed copy of CA35K's client, whose theorems would have to be proved again.

**The condition is about what two ledgers tell, not about schedules.** So one theorem covers each order of payments and each distance between looks. Rejected: a theorem for each schedule.

**A choice is steady if it is the same for the same pairs.** `all-earlier` is, and `if-gaining` isn't. Rejected: a new choice in the client. The brief asks for the reason, and the loss is rare.

**The lower limit has its own statement.** It needs no premise on the choice, so `INCLUDED` says for each of the two which premise it needs.

## Left open

Whether some history of four blocks ends wider. What a further pair does to the limits.
