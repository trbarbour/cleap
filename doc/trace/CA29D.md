# Step CA29D: limits for the union of many blocks from a forest of pairs (27 December)

Source: `doc/TASK-AGDA-CA29.md` (PR 1148), CA29D. Report `doc/reports/REPORT-CA29D.md`. Base `b19ded70933e805712f383c5b68402905aaaf960`, which has CA27F and CA28P. New files only, under `agda/clients/CA29D/`, `agda/test/refused/CA29D/` and `agda/ca29d/`, and the step's own `agda/caf3/inventory/CA29D.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The forest inequalities over any finite family of aligned projections with decidable tuple equality | `Forest.Sums`, `Exact.General` | `upper`, `lower`, `between` |
| A forest in parent-before-child order | `Forest.Forest` | the type; `Forward` |
| Edge weights are CA27F's renamed intersections | `Forest.Blocks`, `OfBlocks` | `joint-exact` and `tuples-right` as premises; `forest-inequalities` |
| Equality for connected occurrences | `Exact.Connected` | `at-most-exact`, both directions; `run.py` |
| Equality for multiplicity at most two | `Exact.Two` | `pairs-exact`, both directions; `at-least-exact`; `run.py` |
| Empty and identical images | | `empty-images`, `identical-images` |
| A triangle with no triple | | `triangle` |
| A cycle: not all edges can be subtracted in the upper limit | `with-cycle` | `cycle-fails`, `cycle-neighbour`, `Cycle` |
| No spanning-tree algorithm | the forest is an argument | |

## Audit of the roots

`CA29D.Forest`, `CA29D.Exact`, `CA29D.OfBlocks` and `CA29D.Controls`, each at `clients/CA29D/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA29D.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca29d/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA29D/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The family and its forest grow at the same end,** so each block's parent is a name for an earlier block. A list of edges with a proof that it has no cycle would need that proof from every client.

**Induction on the blocks, not double counting over tuples.** Double counting needs, for each tuple, that a forest on k vertices has at most k − 1 edges, and an exchange of two sums. Adding one block needs only CA28P's `either-and-both`.

**Connected means that no colouring separates,** not that a path exists. There is no path to construct or to follow, and it still doesn't depend on the order of the blocks.

**The equalities as sums, the limits as differences.** Agda's subtraction stops at 0, so an equality of differences says less.

**The exact count over all choices is included** because it is the thing to compare with, and its proof is one more use of the same induction step.

## Left open

Choosing a good forest. Deciding connectedness from the blocks without listing tuples.
