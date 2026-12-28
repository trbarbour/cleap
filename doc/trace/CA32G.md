# Step CA32G: the mass of a pair of blocks as a product (28 December)

Source: `doc/TASK-AGDA-CA32.md`, CA32G (PR 1315). Report `doc/reports/REPORT-CA32G.md`. Starting commit `be9e3a710e05983cd126d2d6187236abf04083e6`. New files only, under `agda/clients/CA32G/`, `agda/test/refused/CA32G/` and `agda/ca32g/`, and `agda/caf3/inventory/CA32G.tsv`. The step imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. A pair's mass without a list of tuples, for one product of natural weights on visible positions | `Product.pair-mass`, `product` | `PRODUCT`, `pair-right`; steps along lists in `recorded.txt` |
| R2. CA27F's renamed intersection | `pair-mass` takes `joint` | `pair-right`, by CA27F's `joint-exact` |
| R3. CA29F's class formula where it is right | `classes-of` | `as-classes`; `hidden` for where it isn't |
| R4. Hidden completions left out before a mass is given | `product′ false` | `image-mass`; `hidden`, `hidden-apart`; `HiddenTwice` refused; engine `w` |
| R5. Equality with enumeration, or the smallest restriction | `PRODUCT`, without a further restriction | Its proof; engines `m`, `l` against `k` |
| R6. The product as the only restriction | Said in the report | `no-table`; `WeightNoProduct` refused |
| R7. A free hidden bit, a flipped coordinate, repeated positions, a tuple that weighs 0 | Nothing special | `hidden`, `related`, `repeated`, `zeros`; `NotTurned`, `PositionsApart` refused |
| R8. Intermediate sizes | Engine `s` | `recorded.txt` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA32G/{Product,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA32G/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca32g/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA32G/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The weights are a table, not a function with a proof (R1, R6).** Then only products can be asked for, and nobody has to show that a function is one.

**Name by name, as CA24K (R1, R4).** Its list `image` has each tuple once and is made in the same order. So the proof goes along that list, and the program never makes it.

**Counted positions weigh 1 (R7).** They could be taken out of the table instead. Then the number of positions would change at each name, and the proof with it.

**The proof for a block, and not for pairs (R2).** A joint block is a block. So pairs and triples follow, and CA31G's `Same` carries the equality into the limits.

**CA29F's formula as a theorem, not as the program (R3).** Its weights belong to classes, so they would have to be made first, by the same walk.

**A hidden class weighs 1 and 0 there (R4).** Any two weights that add up to 1 would do. 1 and 1 is the mistake that the brief warns of.
