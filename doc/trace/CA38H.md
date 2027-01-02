# Step CA38H: the direct count uses what is known to be empty (1 January)

Source: `doc/TASK-AGDA-CA38.md`, CA38H (PR 1701). Report `doc/reports/REPORT-CA38H.md`. Starting commit `689920221274b8282102c3add399abfbc0aca290`, which contains CA38G. New files only, under `agda/clients/CA38H/`, `agda/test/refused/CA38H/` and `agda/ca38h/`, and `agda/caf3/inventory/CA38H.tsv`. The step imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. A read-only view of proved empty pairs and triples | `View`, `from-ledger` | `True`, `ledger-true`, `view-true` |
| R2. A known zero prunes a superset | `known-next`, `drop` | `known-step`; `few-zeros` |
| R3. The limits are preserved | `turns-skipping` | `around`, `counted-right`, `one-turn` |
| R4. No solve credit is taken | The second credit, in `walk` | `as-before`, `within-credit`; `UsedIsPaid` refused |
| R5. A termination measure decreases | `need` of CA37G | `drop-need`, `enough-of-both`, `why-stopped` |
| R6. A missing entry or a positive count can't stand for a joint block | `told-by`, and a view that holds no number and no block | `silent`; `PositiveIsZero` refused |
| R7. Permutations | `add` writes every order | `either-order`, `all-orders`, `other-places` |
| R8. Conflicting imports | `from-answers`, `denied` | `answers-true`; `conflicts`, `triple-conflicts`, `false-zero`; `FalseZero` refused |
| R9. A ledger with few zeros, and a dense empty one | | `few-zeros`, `dense`; `recorded.txt` |
| R10. Saved solves, cost per lookup, memory and remaining width against CA37G on identical inputs | `ca38h/run.py`, letters Y and G, V and D | `recorded.txt`, `times.txt`, `raw.csv` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA38H/{View,Skip,ViewRight,FromLedger,Landed,OfBlocks,After,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA38H/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings, `Agda.Builtin.Strict` |
| `ca38h/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA38H/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**CA38G's tags are used when the program runs (R1).** A packed joint block doesn't say which blocks it came from. The view is asked by places, so each member carries its choice of blocks and its own block. CA38G has the laws for that already.

**Only the two own blocks are asked for (R2).** Every other pair or triple inside the choice was asked for before. So one look at one cell finds every known pair and triple that matters. That none is missed isn't proved; the model checks it.

**The view holds no number (R6).** It could hand over positive counts too. But the count needs the joint block for its next solves, and a number doesn't give one. Without a number in its type, the view can't be misread.

**A second credit for known answers (R4, R5).** Without it, one unit of solve credit could stand before any amount of work. With it, each budget still bounds what a turn does.

**A 0 that is denied is dropped (R8).** The other way would be to refuse the whole list. The theorem asks that each answer is right or stands beside a right one for the same blocks. A false 0 alone isn't found out, and `false-zero` shows what it does.

**The comparison is an equality with CA37G's own walk (R3, R4).** `as-before` says that CA37G with some credit leaves the same work and pays for the solves and the known answers. So the saving is exact and needs no account of its own.
