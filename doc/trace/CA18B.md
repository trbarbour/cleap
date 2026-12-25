# Step CA18B: derive pruning hints from a generated guard (25 December)

Source: `doc/TASK-AGDA-CA18.md`, CA18B (PRs 625 and 626). Starting commit `e246aad5c507151036597e348246ab60e8d795b5`. Report `doc/reports/REPORT-CA18B.md`. New files only, under `agda/clients/CA18B/`, `agda/test/refused/CA18B/` and `agda/ca18b/`, with their lines in `agda/caf3/inventory/CA18B.tsv`. The runtime, the generator, CA15E, CA11H, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A small landed generated family with an actual constraint | `change` of CA11H, the bounded payment | `Payment.term-seen`, `tree-seen`, by `refl` |
| The lifting, and the subtree where the information is available | `Syntax.run`, `guarded`; before each variable of the sum | `Justified.erased` |
| A justification derived uniformly from syntax | `guard-of`, `Hints.bits`, `hinted` | `Justified.justified`, for every sum |
| Every success below that point entails the announced condition | `needed-right`, `bits-right` | `justified` |
| The pruning theorem for ordered answers at each fuel | `Pruned.answers-kept` | `Payment.same-result`; `replay.py compare` |
| A real refutation before a leaf | `Controls.too-much`, `four-skipped` | By `refl` |
| Satisfiable, contradictory, cut before failure, undecided | `pays-four`, `too-much`, `cut-first`, `no-budget`, `one-at-a-time` | By `refl` |
| A branch-local hint above a successful sibling | `moved` | `moved-loses`, `moved-unjustified`; refused `MovedHint` |
| The work to discover and check hints | `looked`, `visits`; the Python account | `compare` for nodes and constraints; `recorded/count.txt` |
| A second traversal for the status | `settled-report`, `cut-first` | `same-result`; `recorded/count.txt`, last column |
| Where the representation loses the guard, and the bridge | `lost`; `guard-of` with `erased` | `no-target`; `term-seen`, `tree-seen` |
| No handwritten hints | The hints are a function of the guard and the lifted numbers | A second generated query, `Fee` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA18B/{Numbers,Syntax,Hints,Justified,Pruned,Payment,Fee,Forgiving,Controls}` | Verified core | None |
| `test/refused/CA18B/*` | Refused | None |

## Decisions, and what was rejected

**The guard is read from the source term, and not from the tree.** The trees for two targets can be equal, so the tree can't give it.

**The hints stand before each variable, and not at the guard.** At the guard every number has been drawn already. CA15E's counts showed that little is saved there.

**The hints are computed again after each number.** A hint at the root alone can't know the parity that `x` leaves for `y`.

**A choice with two open sides announces nothing.** Announcing what the two have in common needs a comparison of lists of bits and another proof. In a descending `upTo`, the useful bits come first.

**The reader isn't trusted.** Each query checks by `refl` that the generated term and tree are those of the guard that was read. A theorem for all outputs of the generator would be about reflection code.

**A target that is known.** With an unknown target the bounds would need a range on both sides of the guard. No landed query has that.

**`forgiving` was added after a fault went unnoticed.** The landed `lenient` is refused by the reader because of its literal zero, so it doesn't test that the callee is compared.

## Left open

Other shapes of guards. Bits behind an open choice. A direct way from keys to unknowns. Time and memory.
