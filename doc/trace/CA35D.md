# Step CA35D: an exact number if of any four blocks three share nothing (30 December)

Source: `doc/TASK-AGDA-CA35.md`, CA35D (PR 1507), and Tim's request of 30 December, 04:17 UTC. Starting commit `7e6261fac493e606c37f0c6597398a549b8a5fa4`. Report `doc/reports/REPORT-CA35D.md`. New files only, under `agda/clients/CA35D/`, `agda/test/refused/CA35D/` and `agda/ca35d/`, with their lines in `agda/caf3/inventory/CA35D.tsv`. CA34H, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Require a certified empty pair or triple for every four distinct blocks | `Triples.some-in`, `uncovered-in` | `number-covers`, `covered-thin` |
| Read exact intersections or sound inferred zeros from a CA31D ledger | `known`, `unasked` | `unknown-is-no-evidence`, `any-order`; refused `Unknown` |
| Return the number, missing data or a specific uncovered quadruple | `verdict` | `verdict-right`, `enough`, `uncovered-right`, `no-number-ever` |
| Every positive certificate of CA34H suffices on the same ledger | | `suffices`; `as-before` |
| Check the three-bit enumeration | `run.py` | `recorded.txt`, all 2,869,685 families |
| A triangle with the full cube | `triangle` | `counted`, `one-solve-more` |
| Four identical blocks | `four-times` | `the-same`; refused `SameFour` |
| All triples nonempty but no common tuple | `in-a-row` | `not-shown`, `named-late`; refused `InARow` |
| Extra exact answers over the ordinary client, and extra certificates | `run.py` | `recorded.txt`, `times.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA35D/{Triples,Right,Controls}` | Verified core | None |
| `clients/CA35D/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca35d/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA35D/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**Four are named only if all four triples are known to share something.** So one test, `some-in`, is enough. An unknown triple is lacking for the sum anyway, and the verdict says so. Rejected: a third kind of group, four with an unknown triple. It would name the same questions a second time.

**CA34H's verdict and its sum are used as they are.** Only the list of fours is another one. So `suffices` is a statement about lists: what is named here is named there.

**The triple that was found first is asked first.** If it isn't known to share something, no fourth block is looked for. Rejected: a filter over CA34H's list of fours, which has 10,626 entries for 24 blocks of which no three share anything.

**Members of a list in its order (`Picked`)** state which four blocks are meant: each four once, the newest first. Rejected: four names that all differ. Then each four would come in 24 orders, and the walk only finds one.

**One family for all that look the same** in the enumeration. Rejected: a sample. The counts are weighted, and their sums are the review's.

## Left open

A client that has no solves left for all triples could still learn from a few that four are uncovered. That needs a plan for which triple to pay first (CA35S).
