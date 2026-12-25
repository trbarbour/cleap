# Step CA14C: which programs that draw bits count models (25 December)

Source: `doc/TASK-AGDA-AFTER-528.md`, CA14C; `doc/REVIEW-AGDA-THROUGH-553.md`. Report `doc/reports/REPORT-CA14C.md`. Starting commit `996a0f86`. New files only, under `agda/clients/CA14C/`, `agda/test/refused/CA14C/` and `agda/ca14c/`, and the step's own lines in `agda/caf3/inventory/CA14C.tsv`, which the audit gate needs since it went live. The modules import `Kics` only. The script also uses three small helpers of CA11E's script.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A small private syntax: distinct ordered keys, each drawn once before a conjunction | `Program.Atom`, `draw`, `program`, `Distinct` | `RepeatedKey` |
| Translation to `Runtime`'s trees | `program` | 60 random programs |
| Independent meaning, all rows with `false` first | `rows`, `models`, `Sat`; `Paths.reflect`, `models-once` | Truth tables in Python |
| Empty decisions at the start | `none-decided`; the theorems allow others that leave the keys open | `DecidedKey`, `half-the-models` |
| Successful labelled paths match satisfying rows at sufficient fuel | `row-paths`, `paths≅models`; `Order.ordered` for the search | Accepted |
| Ordered agreement | `ordered` | 60 random programs |
| One unit less fuel | `short`, for every smaller fuel | `at-one`; `ShortFuel` |
| Zero variables, contradictory guards | The theorems hold for them | `nothing-drawn`, `contradiction-search` |
| Projection onto a proper subset, with multiplicity by summing over extensions | `Project.extensions`, `visible-paths`, `answer-copies`, `model-total` | `free-copies`, `counted`; `DroppedCopies` |
| A dropped unused draw, a repeated key, a duplicated branch | `Controls`, 5 to 7 | By `refl`; `lost-model`, `two-paths` |
| No solver, no dependence on CA13H | The imports: `Kics` only | `closure.txt` |
| An explicit contract for a later solver | `Contract.Exact`, `InOrder`, `same-bag`, `same-number`, `same-outcome`, `same-at-every-fuel` | `reversed-exact`, `not-exact`; `WrongOrder` |

## Inventory

| Path under `agda/` | Class | Effective options | Builtins reached |
| --- | --- | --- | --- |
| `clients/CA14C/Program.agda`, `Paths.agda`, `Order.agda`, `Project.agda`, `Contract.agda`, `Controls.agda` | Verified core | `--safe --cubical-compatible`, `-W error` | Bool, Equality, List, Maybe, Nat, Sigma, Unit, and `Agda.Primitive` |
| `test/refused/CA14C/` (5 files) | Refused cases, outside both classes: each must fail | The same | |
| `ca14c/models.py`, `closure.txt` | Replay script and record; no Agda | | |

There is no executable support and no foreign code.

## Decisions, and what was rejected

**Rows are defined by recursion on their length**, and not as an indexed family. Matching on such a family needs steps that Agda warns about in this mode, and warnings are errors here.

**A disequality is an equation with the other bit.** As "not equal" it would be a function, and two proofs of it couldn't be shown equal without a further axiom. The count needs one proof for each row.

**The path theorem comes first without a hypothesis.** `all-paths` holds for any keys. The version for distinct keys follows, so the text shows what distinctness removes.

**The order is proved apart from the paths**, by recursion on the draws. Paths alone say nothing about order or status.

**The contract speaks of lists of rows.** A number alone would be enough for counting, but not for returning anything made from the row.

## Left open

Draws that depend on earlier values. An actual solver against the contract. The least fuel for repeated or decided keys as a theorem.
