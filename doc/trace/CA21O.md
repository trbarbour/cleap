# Step CA21O: certify the fee query from the source (26 December)

Source: `doc/TASK-AGDA-CA21.md`, CA21O (PR 724). Starting commit `c48309a1e6ad5744a1ea54d5d133a3edde6903cf`. Report `doc/reports/REPORT-CA21O.md`. New files only, under `agda/clients/CA21O/`, `agda/test/refused/CA21O/` and `agda/ca21o/`, with their lines in `agda/caf3/inventory/CA21O.tsv`. CA11H, CA18B, the runtime, the generator, shared modules, `check.sh`, CI and the pin are unchanged. Nothing is imported from CA20A or CA20M, which had not landed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Start with CA18B's `withFeeᴱ`, `withFeeᴸ` and `tree-of` | `Source` imports all three, and copies none | Agda |
| The source certificate at every fuel, for any target and bounds | `Source.certified` | For all targets, bounds and fuels |
| Follow CA11H's `Linked` | `Source.withFeeᵗ`, derived by the study's `derive` from CA11H's `minusᵗ` and `settledᵗ` | Agda |
| Relate the source's answers to the pairs with `t = (y + suc y) + x` | `Exact.Pays`, `fee-yields` | For all numbers; `Pays` names no search |
| Both directions, with the equality and the multiplicity | `fee-yields` is a one-to-one correspondence; `once`, `listed-once` | The same |
| The generated order in lists | `Closed.closed`, `Exact.found` | An equation of lists; refused `OnesFirst` |
| No dependency on CA20M | No import | `agda/caf2/run.sh roots` lists what is imported |
| Target zero | `Exact.below-the-fee`, `Controls.target-zero` | For all bounds; by `refl` |
| The minimum fee | `Controls.least` | By `refl` |
| A maximum payment and one beyond it | `Exact.highest`, `too-high`; `Controls.greatest`, `one-beyond` | For all bounds; by `refl` |
| Repeated use of `y` | `once`; `Controls.one-draw` | For all numbers; by `refl` |
| Several answers | `Controls.several` | By `refl` |
| Reject a missing fee | `Controls.no-fee-refuted`, for a generated query without it | Refuted; refused `NoFee` |
| Reject an argument swap | `Controls.swap-refuted` | Refuted; refused `BoundsExchanged` |
| A missing general link | None is missing for this query | Report, section 5 |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA21O/*` | Verified core | None |
| `test/refused/CA21O/*` | Refused | None |

There is no executable support, since the brief asks for proofs.

## Decisions, and what was rejected

**The closed form goes through CA18B's `erased`.** It turns the guard into a list of items: `y`, one unit, `y`, `x`. CA11H's own proof follows the generated subtraction, and its lemmas are private and fixed to the order of its query.

**`Pays` states the equation as the source has it,** `(y + suc y) + x ≡ t`. An equation in another form would need an argument that it is the same.

**The multiplicity is stated, and not only membership.** A list with a payment twice would pass a statement in two directions.

**The faulty programs are generated or landed trees.** The missing fee has a query of its own, and the swap uses CA18B's tree with its bounds exchanged. So both are refuted by meaning and not only by their form.

**Lemmas that are private in CA11H were proved again.** To make them public would change a landed study.

## Left open

A translation for any guard that is a sum, in place of one for each query.
