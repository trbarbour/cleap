# Step CA14A: when a cut hides failures only (24 December)

Source: `doc/TASK-AGDA-AFTER-528.md`, CA14A; `doc/REVIEW-AGDA-THROUGH-553.md`. Report `doc/reports/REPORT-CA14A.md`. Starting commit `996a0f86`. New files only, under `agda/clients/CA14A/`, `agda/test/refused/CA14A/` and `agda/ca14a/`. It imports landed modules only: `Kics`, `Link.Follow`, CA10E, CA10G, CA11E, CA12A and CA12B. The script also uses CA11E's account. The step's own lines are in `agda/caf3/inventory/CA14A.tsv`, since the audit gate went live before it landed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A proposition on the actual waiting items | `Harmless.Barren`, `Harmless` | `harmless→nothing` and back; 776 waiting subtrees judged one by one |
| No further success at any larger budget, both directions | `harmless→silent`, `silent→harmless`; `same-ranked`, `same-ranked⁻` | Accepted; 1,821 equations |
| Positions, so that a copy can't disappear | `final→harmless`, `arrives` | `twin-as-set` beside `twin-harmful`; `DelayedCopy` |
| The decision made on the way into a child | `Barren` takes the item's decisions; `barren-decided` | `again-left`, `again-right`, `again-forgotten`; `OtherDecision` |
| Stability under all further resumes | `all-final`, `lasts` | `wasted-always` |
| A nonempty layer with evidence is not exhaustion | `Settled`; `hidden-failure` | `wasted-later`; `EvidenceIsNotTheEnd` |
| An empty layer | `at-the-end` | `ended-settled` |
| An all-failure residual after a success | `wasted` | `wasted-harmless` |
| A delayed duplicate | `twin` | `twin-lists` |
| A decided key with zero fuel | `again` | `again-resumed` |
| A first success at exactly one extra unit; `resume g` adds g + 1 | `next-unit`, `next-unit⁻` | `later-after-2`; `ResumeByOne` |
| A finite bound for the converse | `Bound.bound`, `one-budget` | `bound` compared at every cut; `OneQuietUnit` |
| A complete traversal kept apart from the runtime | `Bound.agda`, which `Harmless` and `Stable` don't import | `closure.txt` |
| When a client could supply cheaper evidence | `Cheap.agda` | `gap-settled` for every k; `silence-is-no-evidence` |

## Inventory

| Path under `agda/` | Class | Effective options | Builtins reached |
| --- | --- | --- | --- |
| `clients/CA14A/Harmless.agda`, `Stable.agda`, `Bound.agda`, `Cheap.agda`, `Controls.agda` | Verified core | `--safe --cubical-compatible`, `-W error` | Bool, Equality, List, Maybe, Nat, Sigma, Unit, and `Agda.Primitive` |
| `test/refused/CA14A/` (5 files) | Refused cases, outside both classes: each must fail | The same | |
| `ca14a/evidence.py`, `closure.txt` | Replay script and record; no Agda | | |

There is no executable support and no foreign code.

## Decisions, and what was rejected

**The certificate speaks of derivations, and not of later results.** "No later budget returns anything" would be true by definition of what we want, and nobody could supply it. The two are proved equivalent.

**One statement for each item, and not one for the whole tree.** The search holds the items, and evidence for one of them can be found without the others.

**The status isn't changed.** A third status "cut, but complete" would need the search to know what it can't know.

**Answers are compared as lists.** A comparison of sets accepts `twin`, where an answer is still missing.

**`need` gives the bound, and not the price of the dearest success.** Both would do. `need` is there for every item, also for one without a success.

## Left open

A client whose source program supplies the evidence. Any measurement.
