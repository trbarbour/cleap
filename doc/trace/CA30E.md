# Step CA30E: the best forest for the upper limit of a union (27 December)

Source: `doc/TASK-AGDA-CA30.md`, CA30E (PR 1202), and Tim's request of 27 December, 20:04 UTC. Starting commit `087b1f369ed54d39dcb70968ec6951830119a4de`. Report `doc/reports/REPORT-CA30E.md`. New files only, under `agda/clients/CA30E/`, `agda/test/refused/CA30E/` and `agda/ca30e/`, with their lines in `agda/caf3/inventory/CA30E.tsv`. CA29D, shared modules, the generator, `check.sh`, CI and the pin are unchanged. No other CA30 step is imported.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Permutation invariance with aligned coordinates | `Plan.in-order`; `OfBlocks.same-tuples`, `same-singles`, `same-pairs`, `same-lower` | Agda, for all plans and all blocks with the same number of positions |
| A chosen forest reoriented into parent order | `Grow.oriented` | `Right.oriented-weight`, Agda; all 3,272 forests of up to six blocks in `recorded.txt` |
| Optimality certified | `Grow.heaviest`, `OfBlocks.lowest-limit` | Agda, for every plan that passes the test; all forests of 6,197 families in `run.py` |
| The three-image example | `Controls.late-hub`, `hub-ordered` | `refl` |
| A disconnected case with zero edges | `Controls.apart`; `two-groups` | `refl`; 851 families in `recorded.txt` |
| Pair solves and weight saved against a fixed star | `counted` in `run.py` | `recorded.txt`, `times.txt` |
| CA29D's limit, and not a new one | `OfBlocks.limit-is` | Agda |
| Smallest negative control with a passing neighbour | `too-low` with `high-enough`; refused `TooEarly`, `NotSolved` | `refl`; Agda's errors |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA30E/{Plan,Grow,Best,Orders,Fewest,Right,OfBlocks,Controls}` | Verified core | None |
| `clients/CA30E/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca30e/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA30E/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**A plan type, and not a permutation beside a forest.** Every value of the type is an order with a forest. No proof that nothing is missing has to be passed along.

**A test of the result, and not a proof of the algorithm.** The theorem holds for any way to choose, so a client with few pairs, or CA30R, can use it as well. A proof that Prim's choice always passes would add no guarantee to a single result.

**Counting blocks without a parent, and not exchanging edges.** An exchange has to cut and join trees. The count needs one map between two short lists, and works across orders.

**Estimates from the single numbers.** They are known anyway, and never too low.

## Left open

That the test always says yes when all pairs may be solved. Which member to place first. What to do when the allowed pairs run out (CA30R).
