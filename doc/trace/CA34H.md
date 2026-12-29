# Step CA34H: an exact number if of any four blocks two are apart (29 December)

Source: `doc/TASK-AGDA-CA34.md`, CA34H (PR 1439), and Tim's request of 29 December, 18:35 UTC. Starting commit `792233c37b65f754441c27bf58c994f6867b4e09`. Report `doc/reports/REPORT-CA34H.md`. New files only, under `agda/clients/CA34H/`, `agda/test/refused/CA34H/` and `agda/ca34h/`, with their lines in `agda/caf3/inventory/CA34H.tsv`. CA33D, CA33R, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A certificate of multiplicity at most three beyond the three classes | `Cliques.verdict` | `nothing-in-four`; `covers`, `no-classes` |
| Accept a checked zero edge in every four distinct blocks | `near`, `groups`, `fours-in` | `with-one-zero`, `crowded-right` |
| The count when the remaining intersections are known | `pairs-in`, `triples-in`, `decided` | `verdict-right`, `enough`; refused `OneMissing` |
| A case where three-colouring fails and the new test succeeds | `wheel` | `the-number`, `no-classes`; the wheel of 40 blocks in `recorded.txt` |
| A complete four-vertex graph can't pass without evidence | `crowded` | `named`, `no-evidence`; refused `FourTogether`, `NotApart` |
| The cost of checking against the class certificate | `run.py` | `recorded.txt`, `times.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA34H/{Cliques,Right,Covers,Controls}` | Verified core | None |
| `clients/CA34H/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca34h/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA34H/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The program looks for the evidence, not the caller.** Rejected: a list with a zero pair for each four blocks, checked by the program. For 40 blocks it has 91,390 entries, and the caller would have to make it. All that such a list can say is in the ledger already.

**One walk for pairs, triples and fours.** What is needed are just the groups of two and three neighbours. Rejected: three separate searches, and a search through all fours, which would look at 91,390 of them for 40 blocks.

**The walk goes only to earlier neighbours of all that were chosen.** So each group is found once, and the lists get shorter fast. Rejected: CA33D's way, which goes through all earlier members for each pair.

**Groups with their depth in the type.** So a list of pairs can be read off groups of any depth from two on, and no case for a wrong depth is there.

**The two sums are proved for lists that leave out zeros,** and then compared with CA33D's sums over all pairs and triples. CA33D's theorem on numbers is used as it is (`Fourth.thin-exact`).

**`covers` speaks of one ledger.** Rejected: only to compare the two on examples. The theorem says that nobody loses a number by the change.

**Bits for pairs that aren't neighbours** make a family of blocks for any graph. Rejected: sets of edges at a point, which have 3 or 5 members and aren't what a block can show.

## Left open

If four neighbours are named, a solve for these four might still show that nothing is in all of them. The test has no place for such an answer, since a ledger holds pairs and triples only.
