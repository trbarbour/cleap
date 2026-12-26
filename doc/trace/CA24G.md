# Step CA24G: where the price rises or falls along the line (26 December)

Source: `doc/TASK-AGDA-CA24.md`, CA24G (PR 866), and Tim's request of 26 December, 14:48 UTC. Starting commit `01be3ec847ba15075c2f918e327ed5881e20bc81`. Report `doc/reports/REPORT-CA24G.md`. New files only, under `agda/clients/CA24G/`, `agda/test/refused/CA24G/` and `agda/ca24g/`, with their lines in `agda/caf3/inventory/CA24G.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Monotonicity along valid candidates, for a coin worth 2 or more | `Price.price-mono`, `line-rises`, `coins-first-falls` | Agda, for all inputs |
| The actual draw prices | `Price.draw-price`, `charged` | Agda, on `CA13D.Draws.draw` |
| The no-fee case with a coin worth 2, against a landed generated query, at every fuel | `Change.change-front` | Agda, on CA11H's `result tied` |
| Order and multiplicity | The same, an equality of lists; `Change.no-hole` | Agda |
| Cut | The same, an equality of outcomes | Agda |
| The hole for a coin worth 1 rejects a stronger theorem | `Controls.hole`, `not-rising`, `not-falling`, `not-front`, `not-end`; refused `MiddleLost` | Agda, on CA23N's generated query; Agda's error |
| The generic lemma apart from the source certificate | `Runs` and `Price` name no generated program | By import |
| A negative control with a passing neighbour | `Controls.neighbour`; the accepted halves of `MiddleLost` and `FirstDear` | Agda |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA24G/{Runs,Price,Change,Controls}` | Verified core | None |
| `test/refused/CA24G/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The monotonicity of CA13D is used and not proved again.** `Price.charged` turns its charge into the price of the two draws.

**No query of our own.** The brief excludes generator edits, and a query with another coin would need new generated code to be certified. The gap is named in the report, section 4.

## Left open

A certified query for a coin worth 3 or more, and which other guards have a price that rises or falls along their line.
