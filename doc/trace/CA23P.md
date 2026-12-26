# Step CA23P: the k-th success with the index of open keys (26 December)

Source: `doc/TASK-AGDA-CA23.md`, CA23P. Report `doc/reports/REPORT-CA23P.md`. Base `401ae43e61226d5f81c315cf2728007e08db45bc`, the first main that has both CA22G (PR 776) and CA22H (PR 777). New files only, under `agda/clients/CA23P/`, `agda/test/refused/CA23P/` and `agda/ca23p/`, and the step's own `agda/caf3/inventory/CA23P.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Replace repeated open-key recounting in successful selection with the index | `Select.marked`, `row-from`, `number-from` | `run.py`: `open-keys` is entered 0 times |
| Prove equivalence | `selected-same`, `ranked-same` | Accepted for every request, number and row |
| Including refusals | The same; `refused-past` | `mixed-three`, `stopped` |
| First rank of an uncovered duplicate | The same | `uncovered`; 76 numbers of `run.py` |
| Inverses under coverage | `rank-select`, `select-rank` | Accepted |
| Preserve the order of the word independently | `row-from` walks the request; `agrees` says what is taken from the index | `row-same`; `request-order`; `not-index-order`, `IndexOrder` |
| Compare early and late results with identical request counts | `run.py`, `measured` | `times.txt`, `raw.csv` |
| No hidden table | | `run.py`: the listing solver is entered 0 times |

## Audit of the roots

`CA23P.Select`, `CA23P.Exact` and `CA23P.Controls`, each at `clients/CA23P/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA23P.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca23p/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA23P/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**Equality with CA22G, not new theorems about the list.** Both functions give the same answer to every request, so all that was proved for the one holds for the other. No coverage is needed for it.

**The request gives the order, the index gives membership.** Storing a position with each key in the index was rejected: it would need a sort for each row, and the walk over the request is needed anyway to fill all positions.

**The powers go down with the index.** Making them for each path from the number at the root would cost as many steps as there are open keys. Dropping one at each split without looking would be wrong for a key that the request leaves out.

**The check of repeated keys is taken out of the path.** CA18D's `consistent` is two tests, and only the one about earlier decisions depends on the path.

## Left open

Skipping whole subtrees by their number of successes, which needs those numbers beforehand. A map from keys to bits in place of the list of decisions.
