# Step CA36G: a sparse agenda for the lower limit that rises triple by triple (30 December)

Source: `doc/TASK-AGDA-CA36.md`, CA36G (PR 1571). Report `doc/reports/REPORT-CA36G.md`. Starting commit `001d878051e87f7514eb0b44309bd2989dde4260`. New files only, under `agda/clients/CA36G/`, `agda/test/refused/CA36G/` and `agda/ca36g/`, and `agda/caf3/inventory/CA36G.tsv`. The step imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. No triple with a proved empty pair | `free`, `wanted` | `FREE-IS-EMPTY`, `NONE-FREE`; `none-of-use`; `EmptyInOneTerm`, `FreeOnesStay` refused |
| R2. Store only terms that are requested | `Threes`, `put`, `notes` | `recorded.txt`: no step in the table where all triples are free |
| R3. The same final bound | `started` with CA35G's `refine` | `SAME-LIST`, `SAME-END` |
| R4. Monotone partial results | The same | `RISING`; engine `s` |
| R5. Prefixes by paid nontrivial solves, with the free ones accounted for | `kept-in`, `reach` | `SAME-FOR-LESS`, `kept-less`, `AS-FAR`; `SameBudgetSameLimit` refused; every prefix of 7,033 compiled families |
| R6. A dense family | Four blocks without a condition; 30 such blocks | `dense`; `recorded.txt` |
| R7. An agenda with no useful triples | Two sides; 15 separate pairs | `none-of-use`; `recorded.txt`; 806 compiled families |
| R8. The last triple raises the bound | Five blocks | `last-raises`; `LastLeftOut` refused; 3,902 compiled families |
| R9. The table and the rest measured separately | Engines `k`, `0`, `a`, `B`, `S` | `times.txt` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA36G/{Sparse,Kept,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA36G/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings, `Agda.Builtin.Strict` |
| `ca36g/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA36G/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**Free triples are dropped when they are asked for (R1, R2).** They could also be taken out of the finished agenda. That is shorter to prove, but then the table still holds them, and the table is what costs most for many blocks.

**The proof goes through one equation (R3, R4, R5).** `SAME-LIST` says that the sparse agenda is CA35G's without its free triples. So the order, the uses and every theorem about a budget come from CA35G's, and no property of the forests is proved again.

**Chains, and not a search tree (R2).** CA35G's table is a function of the number of blocks, with all its places. A chain has the same three levels, so both can be compared level by level in the proof. It ends early, and a level that nobody asked for takes no room. A balanced tree needs an order and a balance in the proof, for fewer steps.

**One mass of a pair for all terms together (R1).** A triple is solved once for all terms. So it can only be left out if it adds nothing to any of them.

**The state and `refine` are CA35G's (R3, R4).** A caller changes one word, `begun` to `started`. A new state with a count of skipped triples was considered. But the skipped ones cost no solve, and `kept-in` counts them where a proof needs it.

**A run without an agenda as the zero point (R9).** Engine `k` works out the masses, the forests and the limits before any triple. The difference to `0` and `a` is then the table with its agenda, and nothing else.
