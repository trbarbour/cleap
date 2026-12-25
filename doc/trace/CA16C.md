# Step CA16C: a cache key taken from the search itself (25 December)

Source: `doc/TASK-AGDA-AFTER-559.md`, CA16C; `doc/REVIEW-AGDA-AFTER-559.md`. Report `doc/reports/REPORT-CA16C.md`. Starting commit `699aec04`. New files only, under `agda/clients/CA16C/`, `agda/test/refused/CA16C/` and `agda/ca16c/`. It imports landed modules only: `Kics` and CA13I, and through it CA10D and CA10E. The script also uses CA11E's tree and text helpers. The step's own lines are in `agda/caf3/inventory/CA16C.tsv`, since the audit gate went live before it landed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Collect the keys inspected in a full bounded run | `Footprint.walk`, `recorded`; `Reuse.recorded-traces` | 60 random trees |
| Undecided lookups, also at zero fuel | `at-home` reports before `incoming` looks at the fuel | `coin-asks`; `ForgottenMiss` |
| Demands relative to the incoming store; own decisions apart | The two lists of `walk` | `again-open`; a wrong account that reports them is refused |
| Matching answers reproduce ordered traces, spare fuel and status | `fits→equal`, `reuse-traces`, `reuse-search` | 215,055 comparisons |
| The test uses only the footprint and the new state | The types of `Matches` and `matches`; `test-sound`, `test-complete` | `shadowed-fits` |
| Safe continuation replay | `reuse-then` | `goes-on-right`, `stale-answers`; `StaleState` |
| Inclusion in the syntactic keys | `within-keys`, `agree→matches` | No loss in the enumeration |
| A strict example with a skipped arm | `skip-fits`, `skip-refused` | 11,340 pairs |
| Tree identity and fuel stay fixed | Both are fixed in every statement | `other-tree`, `other-fuel`; `OtherFuel` |
| The small enumeration, independently | `ca16c/footprint.py count` | All five numbers of the review, in Python and in Agda |
| Decided branch, open root, repeated key, shadowed entries, failed branch, omitted key | `Controls`, 1 to 5 | Accepted; `FailedBranch` |
| Reject the control that forgets the misses | `forgetting-misses` | 40,544 wrong acceptances |
| A first-yield footprint can't justify a full result | `one-answer-is-not-all`; `First.same-peek` for what it does justify | `FirstAnswer`; 1,472 wrong acceptances |
| The cost of recording and testing | `Cost.costs`, `test≤visits`, `once≤` | `favourable`, `unfavourable`; random trees |
| What the hybrid search would need (the coordinator's addition) | Report, section 6 | Argued only |

## Inventory

| Path under `agda/` | Class | Effective options | Builtins reached |
| --- | --- | --- | --- |
| `clients/CA16C/Footprint.agda`, `Reuse.agda`, `First.agda`, `Cost.agda`, `Controls.agda` | Verified core | `--safe --cubical-compatible`, `-W error` | Bool, Equality, List, Maybe, Nat, Sigma, Unit, and `Agda.Primitive` |
| `test/refused/CA16C/` (5 files) | Refused cases, outside both classes: each must fail | The same | |
| `ca16c/footprint.py`, `closure.txt` | Replay script and record; no Agda | | |

There is no executable support and no foreign code.

## Decisions, and what was rejected

**The run keeps two lists of decisions.** One list, as in `Runtime.search`, would need a mark on each entry to tell who made it. With two, a lookup answered at home can't be reported by mistake. The price is a second lookup, and a theorem that ties the recorder to the landed search.

**The footprint holds the answers, and not only the keys.** The test then needs no copy of the old state.

**The footprint is part of what is reproduced.** So it can be kept with the result for the new state too, and fitting is the same as having equal footprints.

**Repetitions are dropped by a separate function.** Built into the search, it would cost comparisons in every run, also where nothing is reused.

**No table is built.** The brief asks for the costs first, and they don't argue for one.

## Left open

Compiled time and live memory. A table of runs with different keys. The rule for a round of the hybrid search.
