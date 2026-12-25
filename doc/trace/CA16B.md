# Step CA16B: what a client of the compressed machine was given (25 December)

Source: `doc/TASK-AGDA-AFTER-559.md`, CA16B (PR 564). Report `doc/reports/REPORT-CA16B.md`. Starting commit `699aec04658327f8d84dddf9de3a7309d8aee0c6`. New files only, under `agda/clients/CA16B/` and `agda/test/refused/CA16B/`, and their lines in `agda/caf3/inventory/CA16B.tsv`. The machines of CA11F and CA13B, CA13C's traces, the runtime, `check.sh`, CI and the pin are unchanged. Nothing comes from an open pull request.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA13C's finite trace over compressed states | `Run.after`, `releases`, with CA13C's own `Op` and `Trace` | The core's mode |
| Equal chunk boundaries, values, phases, pending counts and related states | `same-views`, `same-releases`, `after-alike` | The core's mode; `idly-seen` |
| Prefixes | `views-++`, `after-++`, `at-each-prefix` | The core's mode |
| Zero quota, arbitrary runs of go, repeated takes | Any `Trace` | `idly` |
| Ghost derivation names alongside the compressed steps | `Names.State⁺`, `resume⁺`; `Once.Ghost`, `follow` | `live-erase` |
| The actual branch and item related to the labelled reference | `Names.derive`, `Named`, `_≈⁺_`, `advance-alike⁺`, `resume-alike⁺` | The core's mode; `CrossedStep` refused |
| Erasure to the compressed releases | `Once.history-erase`, `live-erase`, `given-erase` | The core's mode |
| Exactly once for affordable occurrences at settlement | `Once.exactly-once`; `at-most-once`, `affordable` for every trace | `zero-once`, `two-once` |
| All source derivations at exhaustion | `exactly-once-all`, `Source.source-once` | `zeros-once`; `CutIsNotAll` refused |
| The additional invariant, if values are too weak | They are: `Controls.too-weak`. `Named` is the invariant | `too-weak`; `CrossedNames` refused |
| No labels in executable state | CA13B's `Machine` is used as it is | The diff |
| The two-zeros example with separate collections | `Source.zeros-given`, `zeros-seen`, `zeros-which`, `zeros-once` | `refl` |
| A swapped branch label, erased outputs equal | `Source.crossed-unseen`, `crossed-names`; the same in `Controls` | `refl`; `CrossedNames` refused |
| A cut with pending work; a settled cut | `cut-and-pending`; `settled-cut`, `one-never` | `refl` |
| Drained, still holding answers | `full` | `NotCollected` refused |
| A client that reuses an old state | `Once.pays`, `replay-adds`, `replay-names`, `shared`, `either-way` | `again-names`, `unharmed`; `ReplayedState` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `agda/clients/CA16B/{Run,Names,Once,Source,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `agda/test/refused/CA16B/*` | Refused, outside both classes | The core's | None |

`Run`, `Names` and `Once` reach only `Agda.Builtin.Bool`, `Equality`, `List`, `Maybe`, `Nat`, `Sigma` and `Unit`, and `Agda.Primitive`. `Source` and `Controls` also reach `Char`, `Float`, `Int`, `Reflection`, `String` and `Word`, through the generator's link between a program and its source. All are on the core's list.

There is no executable support, no driver and no lowercase directory: nothing here is compiled or timed.

## Decisions, and what was rejected

**The ghost names what the store decides.** Its ways (`Way`) are read off the trie, as the machine's branches are. Carrying the list of decisions in the ghost would be shorter, and would then need the agreement of store and list in the state itself. Reading the labels off the reference would make the result true by definition.

**The relation has the agreement of names in each item.** Each pending item has a function from its ways to names. The relation says that both machines' functions give the same name along the same branches. CA13B's relation follows from it (`forget-names`) and doesn't imply it (`too-weak`).

**The relation is computed by recursion on the two frontiers**, as in CA13B, since matching on an indexed family gives a warning that is fatal here.

**The theorems are carried over from CA13C**, not proved again. Both histories are equal lists of entries, and the statements depend on those entries alone (`exactly-moves`).

**Each operation is shown, not only each release.** `views` has the phase and the pending count after a run without a release too.

## Left open

The hybrid search (report, section 8). A client module that never gives out a state (CA14B's question).
