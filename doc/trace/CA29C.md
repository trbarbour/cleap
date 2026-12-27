# Step CA29C: two ways to tell the keys, on whole plans (27 December)

Source: `doc/TASK-AGDA-CA29.md`, CA29C (PR 1148). Report `doc/reports/REPORT-CA29C.md`. Starting commit `b19ded70933e805712f383c5b68402905aaaf960`. New files only, under `agda/clients/CA29C/`, `agda/test/refused/CA29C/` and `agda/ca29c/`, and `agda/caf3/inventory/CA29C.tsv`. It imports landed modules only: CA10C, CA10D, CA10E, CA11C, CA12D (support), CA13H, CA14C, CA15A, CA15C, CA18D, CA19A, CA19B, CA23F (support), CA23G, CA27D, CA28A and the shared core. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. Compare the index and CA19B's `told` on complete plans | `Reader.read-by` with either one; engines `r`, `o`, `l` | `by-list`, `by-index`, `by-search`; `recorded.txt`, `times.txt` |
| R2. A bound in inspected name bits, with writes and copying | `Cost.opening`, `indexing`, `listing`; `Whole.bill` | `indexing-≤`, `indexing-within`, `listing-≤`, `listing-≥`, `index-plan`; engines `n`, `b`; `OpeningForgotten` refused |
| R3. Long names that share most bits, one name, a mixture of decisions | `Controls`; `ca29c/run.py`, `small` and `whole_plans` | `four-names` to `after-eight`; `recorded.txt` |
| R4. Where the simpler reader wins | `two-positions`, `one-key`, `enough-names`, `index-wins` | `four-names`, `five-names`, `newest-decided`; `FourNamesEnough` refused; `times.txt` |
| R5. Exact observations through several blocks, with an early cut | `Exact.reads`, `reads-on`, `early` | `answers-by-hand`, `left-early`, `for-each-answer`; `OneAnswerTooMany`, `DecisionLost` refused |
| R6. Unary positions apart from names | `Controls.places`; engines `c`, `d`, `v`, `w`, `p`, `k` | `same-conditions`, `no-names`, `with-a-decision`; `SamePlaces` refused; `times.txt` |
| R7. Whether a threshold from the source alone is defensible | Report, section 6 | `enough-names`; the counts and times beside it |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA29C/{Reader,Exact,Told,Cost,Whole,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA29C/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca29c/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA29C/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**One reader with the telling as a parameter (R1, R5).** A second copy of CA23G's reader for the index would leave open whether a difference comes from the copy. CA23G's own reader runs as a third one, and it can't be told apart from the parameterised one.

**CA19B's meanings are put into a list to be counted (R2).** They are functions made from functions, so what a question passes can't be seen from outside. `told-listed` proves that the list gives the very same conditions, so the count belongs to the landed definition.

**The writes for the decisions are charged to each block (R2).** CA27D counted the positions only. The reader starts each block with its own decisions, so the index is made anew.

**The lower bound has the price as its premise (R4).** "All names are open and different" is `need n δ ks ≡ n`, which CA19A's `number` turns into "no condition is told". No new notion of difference is needed.

**`bill` follows the reader and isn't a sum over all blocks (R5).** The sum over blocks is an upper bound only, and it hides what an early cut saves.

**No reader that takes its price from the index.** It would change more than the brief's comparison. The report proposes it.
