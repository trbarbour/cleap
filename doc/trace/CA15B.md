# Step CA15B: which assignments one lazy search path stands for (25 December)

Source: `doc/TASK-AGDA-CLP.md`, CA15B, and "Common acceptance". Report `doc/reports/REPORT-CA15B.md`. Starting commit `b1fc737`, chosen by the coordinator; the brief names `202c9188`. New files only, under `agda/clients/CA15B/`, `agda/test/refused/CA15B/` and `agda/ca15b/`, and the step's own lines in `agda/caf3/inventory/CA15B.tsv`. The modules import `Kics` only. The script also uses four small helpers of CA11E's script.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A finite fragment with deterministic leaves, failure and Boolean tests by key; repeated reads and unused keys | `Program.Lazy` | `two-paths`, `unread-all`; 60 random programs |
| No independent branch labels at first | `Lazy` has none; `Later.either` adds one | `doubled-paths` |
| Execution under a total valuation, apart from the search | `Program.run`, which imports `Kics.Base` only | `closure.txt` |
| Each terminal path with the partial assignment that it demanded | `Regions.paths`; `right`, second part | `lazy-paths` |
| Every total row follows exactly one feasible path, failures included | `follows`, `one-path` | The script's grouping of rows |
| The region is precisely the consistent extensions | `follows` in both directions; `Count.filled` | The script |
| Cut regions at bounded fuel | `End.waiting`; no theorem but `ended` and `enough` has a hypothesis on the fuel | `cut-paths`, `cut-shares`; `ShortFuel` |
| The size from the unread keys | `Count.region-size`, `all-counted`, `counted` | `lazy-sizes`; `OccurrencesAsRows` |
| `if x then y else False`: three successes, four rows, two values | | `lazy-paths`, `lazy-counts` |
| The later constraint `y = true` | `Later.narrowed`, `carried` | `later-paths`, `regions-narrowed` |
| Choosing `false` too early loses a continuation | `too-early`, for every unread bit | `answer-lost`, `hurried-search`; `EarlyFalse` |
| A repeated-key guard and an unreachable inconsistent path | `known` is looked up before each read | `three-ways`, `no-row-fits` |
| One duplicated alternative, and where disjointness breaks | `twice` | `two-owners`, `too-many`; `ForgottenLabel` |
| What data restores it | The label as a bit of the row; `one-path` | `one-owner` |
| Link to the reference search | `Link.searched` | `shared-search`; `SharedKey`; the script |
| What the hybrid search would need (coordinator) | Report, section 8; `resume` for the part that is proved | `gone-on` |

## Inventory

| Path under `agda/` | Class | Effective options | Builtins reached |
| --- | --- | --- | --- |
| `clients/CA15B/Program.agda`, `Regions.agda`, `Count.agda`, `Link.agda`, `Later.agda`, `Controls.agda` | Verified core | `--safe --cubical-compatible`, `-W error` | Bool, Equality, List, Maybe, Nat, Sigma, Unit, and `Agda.Primitive` |
| `test/refused/CA15B/` (5 files) | Refused cases, outside both classes: each must fail | The same | |
| `ca15b/regions.py`, `closure.txt` | Replay script and record; no Agda | | |

There is no executable support and no foreign code.

## Decisions, and what was rejected

**A partial assignment is a row of optional bits**, and not a list of decisions. A list can hold two opposite values for one key, and then "consistent" is a further hypothesis. `Link.Agree` relates the two.

**A stopped path keeps its program.** With a bare mark, a count at bounded fuel would only have bounds.

**Places in a list of paths, and no separate type of paths.** A place has an order, and two equal entries stay apart.

**The label is a bit of the row.** A separate kind of label would need its own version of every theorem.

**CA14C's rows aren't imported.** The brief asks for a study that needs no sibling. The few definitions that both have are small.

## Left open

Conditions between bits. Regions for the hybrid search. Several nested alternatives. Regions of generated programs.
