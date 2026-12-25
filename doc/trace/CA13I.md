# Step CA13I: which decisions a search cache may forget (24 December)

Source: `doc/TASK-AGDA-PARALLEL-502.md`, CA13I; `doc/REVIEW-AGDA-DURING-502.md`. Report `doc/reports/REPORT-CA13I.md`. Starting commit `fc304421`. New files only, under `agda/clients/CA13I/`, `agda/test/refused/CA13I/` and `agda/ca13i/`. It imports landed modules only: `Kics`, CA10D and CA10E. The script also uses CA11E's account.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A finite overestimate of the keys, both sides included | `Keys.keys` | `too-careful` shows that it can be too large, `without-b` that a key can't be dropped |
| Lookup agreement, and no equality of stores | `Agree`; `both-extended` | `they-agree`, `not-the-same` |
| Same ordered answers, multiplicities and status | `same-search` | Accepted; 60 random graphs |
| A decided key at zero fuel; both states extended at an open key | The clauses of `same-searchC` | `used` is at fuel 0; requests with fuel 0 |
| A private finite cache with explicit identities and justified denotations | `Cache.Graph`, `tree`, `Cell`, `Entry` | `refused/CA13I/OtherNode` |
| Hits and misses against uncached evaluation | `cached-search`, for any table | 360 requests |
| Insertion orders, irrelevant decisions, repeated keys | `one` and `two`, `small` | `second-hit` |
| A changed relevant bit | `three`, `another-answer` | `second-miss`; `ChangedBit` |
| Why dropping fuel is unsafe | `without-fuel`, `both-cut`; `reusable` for the safe case | `DroppedFuel`; a wrong model fails on 20 graphs |
| Why a full final state can't be reused | `stale` | `StaleState` |
| The stronger contract | `Replay.Trace`, `replayed`, `replay-elsewhere` | `forgotten`, `too-much`; traces compared with paths |
| Key construction cost and hit count, favourable and unfavourable | `prepared`, `work`, `uncached` | `ladder-costs`, `revisits-costs`, `comb-costs` |

## Inventory

| Path under `agda/` | Class | Effective options | Builtins reached |
| --- | --- | --- | --- |
| `clients/CA13I/Keys.agda`, `Replay.agda`, `Cache.agda`, `Controls.agda` | Verified core | `--safe --cubical-compatible`, `-W error` | Bool, Equality, List, Maybe, Nat, Sigma, Unit, and `Agda.Primitive` |
| `test/refused/CA13I/` (5 files) | Refused cases, outside both classes: each must fail | The same | |
| `ca13i/cache.py`, `closure.txt` | Replay script and record; no Agda | | |

There is no executable support and no foreign code.

## Decisions, and what was rejected

**Agreement is about lookups, and not about lists.** Equal lists would be simpler to compare, but would miss every state that was reached in another order.

**The keys belong to the tree, and not to the state.** A set of the keys that were actually read would be smaller. It would need the search to run first, and a second argument about what a changed key could newly reach.

**The table is typed by the graph.** A map from numbers to entries would need a separate invariant that each entry belongs to its number. Here a wrong entry can't be written.

**Each result carries its proof**, so correctness holds for any table and not only for one that began empty.

**An exhausted result isn't yet reused at larger fuel.** `reusable` allows it. The cache leaves it out to keep the lookup rule plain.

**Costs are counted, not timed.** The brief asks for construction cost and hits, and counts are exact and reproducible.

## Left open

Compiled time and live memory. A cache of traces. Finding shared parts of a tree automatically.
