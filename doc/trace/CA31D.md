# Step CA31D: a smaller upper limit for a union, from two earlier blocks (28 December)

Source: `doc/TASK-AGDA-CA31.md`, CA31D (PR 1259), and Tim's request of 28 December, 03:28 UTC. Starting commit `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7`. Report `doc/reports/REPORT-CA31D.md`. New files only, under `agda/clients/CA31D/`, `agda/test/refused/CA31D/` and `agda/ca31d/`, with their lines in `agda/caf3/inventory/CA31D.tsv`. CA29D, CA30E, CA30R, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The two-earlier-image upper limit for CA30R's ledgers | `Two.discount`, `savings`, `two-limits` | `discount-fits`, `savings-fit`, `after-questions`, `union-within`, Agda |
| One parent as a fallback | `largest-low` | `one-counts` |
| Dominance with the same plan | `two-limits` takes CA30R's plan | `no-less-saved`, `no-higher`, `never-worse` |
| Unknown triples | `possible` | `possible-enough`; `triangle`, `three-bits`; refused `UnknownTriple` |
| Exact for three images with full counts | `Twofold`, `All-asked` | `exact-after`, `three-exact`; `all-small` |
| A checked failure with a lower triple estimate | `low-triple-fails` | 6 instead of 7; refused `LowTriple` |
| The triangle, the three bits, the four-image pair | `Controls` | `triangle`, `three-bits`, `same-numbers`, `two-numbers`, `undecided`; refused `NotDecided` |
| Additional lookups and solves counted separately | `counted` in `run.py` | `recorded.txt`, the last four columns |
| No permutations in the executable path | Only the plan's order is used | Permutations occur in `run.py` alone, for the comparison |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA31D/{Two,Right,Controls}` | Verified core | None |
| `clients/CA31D/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca31d/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA31D/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**A stronger condition on a ledger, beside CA30R's.** Rejected: CA30R's `Right` alone. It allows a solved triple that is too low, and with one the new limit is wrong.

**The best choice as a value, not as a name.** The limit needs only the number. Rejected: a plan with up to two parents for each block, which needs a proof that the best one was found before dominance follows.

**CA30R's way first, then more triples.** So the first solves are the same as CA30R's, and `never-worse` holds for each allowance. Rejected: a new order for all questions, which couldn't be compared solve by solve.

**The best promise first.** A promise is an upper limit of what its answer can give. So nothing is lost by stopping when it isn't above the best choice so far.

**A solved triple is looked for under both pairs with the newest block.** That is where every question of a plan puts it, and these two cells are at hand already. Rejected: all six places, which costs more lookups for questions that no plan asks.

## Left open

A better order of the blocks for this limit. A fair division of a small allowance over the blocks. The converse of `exactly-the-number`.
