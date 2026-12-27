# Step CA26S: the interior count (27 December)

Source: `doc/TASK-AGDA-CA26.md`, CA26S (PR 975), `doc/REVIEW-AGDA-CA25.md`, "Counting without walking the line", and Tim's request of 26 December, 22:43 UTC. Starting commit `8ed1a24ee1e9a7343b0d68d5f42c4fe82ea14054`, the first `main` that contains CA25L (PR 929) and CA25M (PR 944). Report `doc/reports/REPORT-CA26S.md`. New files only, under `agda/clients/CA26S/`, `agda/test/refused/CA26S/` and `agda/ca26s/`, with their lines in `agda/caf3/inventory/CA26S.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The enumerator's own step and gain | `Line.prepare`, on `CA25L.Enumerate.Coins`; `Points.points-are` | Agda, for all inputs |
| The interior count | `Line.inner`, `counted`; `Right.price-is`, `counted-right`, `answers-right` | The same |
| Ordered updates for rising and falling prices | `Line.update`; `Updates.update-right`, `update-answers` | The same; 17,064 lines in `recorded.txt` |
| Equal coefficients separately | `level` in `Line`, `Updates.level-update`; `Controls.level-parts`; refused `AlwaysBehind` | The same; Agda's error |
| Empty, singleton, tied and non-coprime cases | `Controls.empty`, `single`, `tie`, `divisor` | `refl`; the grid of `run.py` |
| The endpoints tested directly, once for a singleton | `Line.split`; `Controls.ends-not-linear`; refused `LinearEnds` | Agda; Agda's error |
| The initial search measured apart from later grants | `JOBS` in `run.py`; `Work.search-few`, `counted-cost` | `raw.csv`, `table.txt`, `memory.txt`, `recorded.txt`; Agda |
| An independent model | `solved`, `price` in `run.py` | 102,448 requests |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA26S/{Line,Points,Right,Updates,Work,Controls}` | Verified core | None |
| `clients/CA26S/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca26s/Main` | Outside both, input and output | Its postulate `each-line` |
| `test/refused/CA26S/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The price between the ends is an equation of sums.** With natural subtraction each slope would need its own formula, and side conditions with it.

**The slope is read from the step and the gain, and not from the worths.** So the count needs no premise. That it fits the worths is needed only where CA25L's direction is used (`rising-is`, `falling-is`).

**The step is computed once and handed on.** CA25L's `line₂` computes it again at each solution when compiled. It isn't changed here, since it belongs to an earlier study.

**Two walks as baselines.** Against `line₂` alone the count would look better than it is.

## Left open

A first search by Euclid's algorithm. The connection with a generated query with both worths above 1 (CA26L).
