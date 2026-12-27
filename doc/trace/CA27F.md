# Step CA27F: how many tuples two blocks show together (27 December)

Source: `doc/TASK-AGDA-CA27.md` (PR 1016), CA27F. Report `doc/reports/REPORT-CA27F.md`. Base `d4b040b4e08da41f331411834f5893cb8300a5ec`. New files only, under `agda/clients/CA27F/`, `agda/test/refused/CA27F/` and `agda/ca27f/`, and the step's own `agda/caf3/inventory/CA27F.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Union of the projections of two CA24K blocks | `Union.in-either` | `either-right`, `union-lists` |
| A common ordered Boolean interface | `Block j`, its `selected` positions | `exchanged` |
| Rename hidden positions apart | `older`, `newer`, `moved` | `sat-moved`, `picked-moved` |
| Equate corresponding selected bits in a joint store | `equations`, `joint` | `equal` |
| Projecting the joint solutions gives the intersection | | `joint-exact` |
| Union + intersection = left + right for distinct tuples | | `sum` |
| A hidden conflict that disappears under renaming | | `hidden-conflict`, `not-shared-names` |
| Disjoint visible sets | | `apart`, `disjoint` |
| Equal images with different numbers of completions | | `unequal-rows` |
| Small exhaustive tables | `by-table`, `common-by-table` | `all-small` |
| Smallest negative control and a passing neighbour | `unrenamed`; plain addition | `not-shared-names`, `not-added` and their neighbours; the refused files |

## Audit of the roots

`CA27F.Union`, `CA27F.Exact` and `CA27F.Controls`, each at `clients/CA27F/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. No module declares a primitive or binds a builtin. The files under `test/refused/CA27F/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**The intersection is a block.** To list one block and test each tuple against the other was rejected: it makes up to 2^j tuples. A block needs nothing new, and can be joined again.

**Names side by side by the type** (`w₂ + w₁`), with CA18C's and CA19D's reindexing. Fresh numbers with a proof that they are apart were rejected: here two names of different blocks can't be equal.

**Numbers about any list.** The theorems speak of every list that has the tuples once each, so they don't depend on the order in which `union` lists them.

**A doubling of its own.** CA15B's `twice^` is too slow inside Agda for many classes, and it is shared, so it wasn't changed.

## Left open

More than two blocks. The cost of the joint store. Weights on tuples.
