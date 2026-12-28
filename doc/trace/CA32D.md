# Step CA32D: a smaller upper limit for a union, from any number of earlier blocks (28 December)

Source: `doc/TASK-AGDA-CA32.md`, CA32D, and `doc/REVIEW-AGDA-CA31.md`, "A discount using more neighbours" (PR 1315), and Tim's request of 28 December, 14:41 UTC. Starting commit `be9e3a710e05983cd126d2d6187236abf04083e6`. Report `doc/reports/REPORT-CA32D.md`. New files only, under `agda/clients/CA32D/`, `agda/test/refused/CA32D/` and `agda/ca32d/`, with their lines in `agda/caf3/inventory/CA32D.tsv`. CA29D, CA30E, CA30R, CA31D, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The discount for any subfamily of distinct earlier blocks | `Many.gain`, `Choice`, `kept` | `gain-fits`, `most-fits`, `savings-fit`, for every choice, Agda |
| Under CA31D's `Sound` | The same ledgers | `many-enclosed`, `after-questions`, `union-within` |
| Each side summed before the subtraction | `gain` | `gain-fits` |
| The best earlier discount stays | `with-many` starts from CA31D's `discount-of` | `discount-within` |
| Dominance for a fixed plan | `many-limits` takes the plan as an argument | `no-less-saved`, `no-higher`, `never-worse` |
| Exact with full data and at most three blocks for each tuple | `AtMostThree`, for any order of the blocks | `exact-after`, `three-each-exact`, `gaining-each-exact` |
| Four identical images | `four-same` | `same-images` |
| A row across three disjoint columns | `three-crossed`, `three-by-three` | `crossed`, `nine-crossings` |
| An unsolved triple | `outside` | `unsolved`, `one-missing`; refused `Unsolved` |
| Discounts that don't fit together are added | `added` | `added-fails`; refused `Added` |
| A callable variant with all earlier blocks | `Blocks.with-everyone` | `solve-around`, `solve-within`, `one-solve-more` |
| The cost of the high numbers of triples (review) | `counted` and `measured` in `run.py` | `recorded.txt`, `times.txt` |

Beyond the brief: `if-gaining`, a choice that is never worse than all earlier blocks (`gaining-no-higher`).

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA32D/{Many,Right,Controls}` | Verified core | None |
| `clients/CA32D/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca32d/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA32D/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**CA29D's lower limit, used for the overlaps.** What X shares with the chosen blocks is a family of its own. CA29D already has the lower limit for the number of its union, and when it is reached. So nothing about lists of tuples is proved again. Rejected: a new count over how often each tuple occurs.

**A choice is a list of answers, one for each earlier block.** So none can be taken twice, and no premise about names is needed. Rejected: a list of names with a proof that they differ.

**The estimate of a triple is an argument of a choice.** The limit uses the highest possible number. The question which triples are worth a solve uses the certain one. Both use the same function.

**Those that gain, one after the other.** This is a theorem for any estimate, also a wrong one: leaving out a block that brings nothing never loses anything. Rejected: the best of all choices, which are 2^k for k earlier blocks. The report says how often it would be better.

**CA31D's way first, then more triples.** So `never-worse` holds for each allowance. Rejected: a new order for all questions, which couldn't be compared solve by solve.

## Left open

An order of the blocks for this limit. A fair division of a small allowance. A better lower limit, which now is the weaker one for the planes.
