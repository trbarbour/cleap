# Step CA29F: weigh a partial result by products (27 December)

Source: `doc/TASK-AGDA-CA29.md`, CA29F (PR 1148). Report `doc/reports/REPORT-CA29F.md`. Starting commit `b19ded70933e805712f383c5b68402905aaaf960`. New files only, under `agda/clients/CA29F/`, `agda/test/refused/CA29F/` and `agda/ca29f/`, and `agda/caf3/inventory/CA29F.tsv`. It imports landed modules only: CA10C, CA12D (support), CA13H, CA15B, CA15D, CA18H, CA21J, CA23F (support), CA24K, CA27E and the shared core. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. One explicit nonnegative weight for each free Boolean class and bit | `Weights.Weights`, `Table`, `taken` | The type: a pair of `Nat` at each free name, none at a defined one; `decided` |
| R2. A row weighs the product | `Weights.row-weight` | Engines `b`, `a` in `recorded.txt` |
| R3. The weight of a fibre from fixed contributions and hidden sums | `Weights.fibre`; the two apart: `fixed`, `hidden-sum` | `parted`; `one-seen`; engines `w`, `s`; `HiddenForgotten` refused |
| R4. Equal to the sum over the extensions of an attainable tuple | `Exact.over-choices`, `fibre-right` | `tuple-weight-right`, `over-rows`; engine `l` |
| R5. Zero factors | No premise that a weight is positive | `zeros`, `rows-there`; 539 requests in `recorded.txt` |
| R6. Complemented occurrences | `Weights.seen`, by CA27E's `shown-bit` and `turn-if` | `negated`, `with-opposite`; `SignForgotten` refused; engine `x` |
| R7. Duplicate selected positions | One factor for each class, none for a coordinate | `repeated`; `CountedTwice` refused |
| R8. A correlated weight that the factors can't represent | `Controls.if-equal` | `diagonals`, `no-pairs`, `margins`; `CorrelatedAsProduct` refused |
| R9. Random sampling outside the proof | Nothing is drawn | No module here has a source of random bits |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA29F/{Weights,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA29F/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca29f/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA29F/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The weights have the shape of the store (R1).** There is a pair where the store has a free name, and none elsewhere. So too few or too many weights aren't accepted, and no proof about lengths is needed. A function from names to weights would also give numbers to defined names, which a reader could take for counted.

**The product follows CA27E's recursion (R3, R4).** Each step of `fibre` stands beside a step of `extension`, and the proof is one induction. A product over a list of classes would first need a proof that the list has the classes of the store.

**The weight is a number for every tuple, attainable or not (R4).** The theorem about the extensions needs no premise. Only the reading as "rows that show v" does, and it is stated apart, with CA27E's `extensions-exact`.

**The two factors are a theorem, and `fibre` doesn't use them (R3).** One pass is enough for one tuple. For many tuples of one block a caller can work out `hidden-sum` once, and `parted` allows it.

**Natural numbers and no fractions (R1, R9).** The laws needed are those of a sum and a product, and CA10C has them. Proportions belong to a draw, which is outside.
