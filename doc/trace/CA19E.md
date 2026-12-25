# Step CA19E: counting completions without listing them (25 December)

Source: `doc/TASK-AGDA-CA19.md`, CA19E; `doc/REVIEW-AGDA-THROUGH-652.md`. Report `doc/reports/REPORT-CA19E.md`. Base `c353322ba229bb862f5ac0eda121e833d5f614bd`. The branch starts at `b28f1b6`, which adds planning documents only. New files only, under `agda/clients/CA19E/`, `agda/test/refused/CA19E/` and `agda/ca19e/`, and the step's own `agda/caf3/inventory/CA19E.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from another CA19 package or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA18H's extension laws with one CA18C residual family | `Factor.weight-counts`, by `doubles` (`fresh-count`) and `told-factor` | Accepted; two faults in `weight` refused |
| A class with both free and forced bits | The stores of CA18C's answers after refinement | `forced`, `one-and-two` |
| Sum over the alternatives | `Count.all-completions` | `account-size` |
| A proved free factor where valid | `weight`, `groups-for` | `ForcedAsFree` |
| Equality with the length of the actual narrowed readout | `Readout.delivered-size`, `specified-size` | Accepted, for all programs, fuels and conditions |
| Intermediate lists avoided, enumeration that remains | Report §4 | `wide-numbers`, `wide-tested` |
| The 2, 4, 1 example with separate observers | `derivations`, `all-completions`, `results` | `two-four-one`, `both-listed` |
| Zero children | A contradiction, a failure, a stopped path | `no-children`, `later` |
| A shared bit | `twice-x`, `x-and-not` | `shared`, `shared-tells` |
| Unequal numbers of extensions above the parents | `x-or-y`; `either-true` | `one-and-two`, `per-parent` |
| Reject multiplication by the domain size after arbitrary filtering | `by-domain-size` against `tested-size` | `DomainSizeAfterTest`, `EqualChildren` |
| Do not count proofs | `weight-counts` counts rows; `by-proofs` is the wrong way | `ProofsCounted` |

## Audit of the roots

All four are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`: `CA19E.Count`, `CA19E.Factor`, `CA19E.Readout` and `CA19E.Controls`, each at `clients/CA19E/<name>.agda`. Beside each other they reach `Kics.Base`, `Kics.Bag`, `Kics.Outcome`, `Kics.Runtime`, modules of CA13H, CA15B, CA15C, CA15D, CA18C and CA18H, and the builtin modules `Agda.Primitive` and `Agda.Builtin.` `Bool`, `Equality`, `List`, `Maybe`, `Nat`, `Sigma`, `Unit`. Nothing is excluded. The files under `test/refused/CA19E/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The parents are the older bits of one store, and above that the alternatives.** CA18H's laws hold for one store. Between alternatives there is only the sum, because their numbers can differ.

**CA13H's `models` is not used.** It is the same number (`one-number`). The brief asks for the factor from CA18H's laws, and `models` calls itself twice for a free bit.

**A test on what is seen, beside the conditions of the store.** With conditions alone every number is a power of two for each success, so the fault that the brief names couldn't be shown inside one success. `groups` splits on the bits that are seen and on nothing else.

**The groups are made after projection.** CA18C's answer shows the whole row beside the visible bits. Before projection every bit would be seen, and nothing would be saved.

**`groups` is proved with lists, and `weight` with CA18H's laws.** CA18H sums over the older bits and extends by the newest. A test of the newest bit is taken first in `groups`, and its two sides are added, so the two sums run in the other order.

## Left open

The rows across a whole search as a list without repetition. Alternatives merged after the last condition. Private bits of one alternative.
