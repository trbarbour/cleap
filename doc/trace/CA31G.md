# Step CA31G: the forest inequalities for weighed tuples (28 December)

Source: `doc/TASK-AGDA-CA31.md`, CA31G (PR 1259). Report `doc/reports/REPORT-CA31G.md`. Starting commit `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7`. New files only, under `agda/clients/CA31G/`, `agda/test/refused/CA31G/` and `agda/ca31g/`, and `agda/caf3/inventory/CA31G.tsv`. The step imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. CA30D's inequalities for natural masses on visible tuples | `Exact.Weighed`, `OfBlocks.mass` | `forest-masses`, `triple-masses`, `limits`; engines `m`, `l`, `e` |
| R2. One common weight for each aligned tuple | The one function `w` in `Weighed`; `Combine.Fits` | `own-limits`, `limits-right` |
| R3. Unit weights recover the old result | `unit-mass`, `unit-sums` | `unit-triples`; `all-one`; engine `d` against `l` |
| R4. Equality conditions for positive support | `Weighs` | `corrected-when`, `upper-when`, `lower-when`; `unconnected`; `AnyWeight` refused |
| R5. A consistent signed relabelling, by CA30G | `OfBlocks.by-signs` | `relabelled`, `relabelled-mass`, `relabelled-fits`; `relabelling`, `not-turned`; `NotTurned` refused |
| R6. Hidden completions with other masses for the same tuple | `Controls.with-hidden` | `hidden-completions`, `by-order`, `hidden-neighbours` |
| R7. No automatic combination of those | `combine`, `limits-of` | `no-common`, `no-limits`, `answered`; `HiddenCompletions` refused; engine `o` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA31G/{Exact,Combine,OfBlocks,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA31G/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca31g/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA31G/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**A thing of mass m is m things (R1, R4).** CA29D and CA30D are about any members that show finitely many things. So their theorems are used as they are, for pairs of a tuple and a number below its weight. Doing the inductions again with weights would repeat both steps. The price is that masses must be natural numbers.

**A tuple's weight belongs to the tuple (R2).** With a weight for each block and tuple the sums still exist, and depend on the order of the blocks (`by-order`).

**The decision carries its reason (R7).** `combine` gives one weight for all, or two blocks and a tuple with two weights. A yes or no would leave the caller to look for it, and the proofs apart from the program.

**Only shared tuples are compared (R2, R7).** Blocks may give any weight to tuples that they don't show, or that no other block shows.

**No repair (R6).** Dividing by the number of hidden completions gives no natural number in general. The caller can choose the hidden name's weights so that they add up to 1.
