# Report: step CA33S (remembered clears over the map of families)

29 December 2026 · Claude for Timothy Barbour · Brief: CA33S in `doc/TASK-AGDA-CA33.md` (PR 1378) · Builds on [CA33K](REPORT-CA33K.md) and [CA33L](REPORT-CA33L.md) · Trace [`doc/trace/CA33S.md`](../trace/CA33S.md) · Base `881f1fa227d1d0279b638cf28098b3662df3754a` · Sources [`agda/clients/CA33S/`](../../agda/clients/CA33S), [`agda/test/refused/CA33S/`](../../agda/test/refused/CA33S), [`agda/ca33s/`](../../agda/ca33s)

## 1. Answer

**Remembered clears now cost about as much as clears that remember nothing.** CA33L compared every session with every wish. Here the wishes about one version stand in a map, with their number beside them, and CA33K's ledger says how many sessions have the version. Whether somebody still keeps it is one subtraction.

| Proved for any history | Name |
| --- | --- |
| The same is told and charged as by CA33L's scan, and the sessions and wishes are the same | `told-same`, `charge-same`, `alongside` |
| **After every command, places that nobody keeps are gone.** If all sessions with a version wish, their common part has no places | `nothing-left-over` |
| Each session with a version keeps it or is counted once among its wishes | `accounted` |
| There are at most as many wishes as sessions | `wishes-few` |

`nothing-left-over` is stronger than CA33L's `last-one-goes`, which is about one release. It holds however forks, lookups that replace an index, clears and releases follow each other.

256 sessions of one family, replies only, with an index of eight places:

| History | Scan (CA33L) | **Maps** | Thrifty (CA33K), remembers nothing |
| --- | ---: | ---: | ---: |
| 2,048 clears while a sibling keeps the index | 413 ms | **8 ms** | 9 ms |
| 8 rounds: all but one ask, that one goes, a lookup, a fork | 303 ms | **10 ms** | 9 ms |
| All ask, half of them for the other side, then 2,048 clears | 32 ms | **20 ms** | 9 ms |

**The last history is the weak case.** When all wish, but for parts that lie apart, each further clear walks through all wishes about that version. With 4,096 sessions that is 192 ms against 45.

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

`Wishes` is a map from each version to `Asks`: how many wishes there are, and each session's part under its name. A version without wishes isn't kept.

| Event | Effect |
| --- | --- |
| Open, fork | None on wishes |
| Lookup | The session's wish ends. If the index was replaced, all wishes about the old version go in one step |
| Clear | The session's earlier wish ends, the new one is added, and the version is settled |
| Release | The session's wish ends, the ledger's row gets smaller, and the version is settled |

**Settling** is one search in the map of wishes and one in the ledger. Only if the two numbers are equal are the parts looked at, in one walk. If the common part has places, CA33K's walk along the family hands the smaller index out.

The question, places and family are taken from the session that asks or goes. All sessions with one version have the same content, so no holder has to be looked for.

**Everything else is CA33K's,** and the rule for when a clear is made is CA33L's.

## 3. What is proved

For all requests, fuels and earlier decisions, any slots and budget, and any history:

| Statement | Name |
| --- | --- |
| The map has each session's part, and its numbers count the list of wishes. Nothing more is kept | `Shows` |
| The row of a version is its keepers and its wishes | `each-counted`, `keepers-left`, `accounted` |
| **The common part doesn't depend on the order.** It lies in each part and is one of them or the whole index, and there is only one such part | `only-one`, `same-agreed` |
| Settling leaves the same pool, table and wishes as the scan | `settle-same` |
| So does each command | `command-same` |
| **Told, charge and pools are the scan's** | `told-same`, `charge-same`, `alongside` |
| At most the budget is charged | `charge-within` |
| The words are CA31L's, at any two budgets | `as-in-CA31L` |
| **No places wait that nobody keeps** | `step-spent`, `nothing-left-over` |
| As many wishes are remembered as in the list, so no more than sessions | `wishes-few` |

No conjecture failed in this step.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| CA33L's early clear, and its two families | The charges of the scan | `beside` |
| One session asks three times | One wish all the time | `once-each` |
| **Use and replacement between the wishes** | Written out for three versions: a lookup ends one wish, a longer index ends the other, and the second version goes with its second wish | `in-turn` |
| A fork of a session that wishes | It keeps the version until it goes | `fork-keeps` |
| Wishes for two sides | Both stay, until one session goes | `wait-apart` |

**Wrong ways,** each with a passing neighbour:

| Wrong | Refuted by |
| --- | --- |
| A second wish of a session counts beside its first | `one-voice`, `TwiceCounted`: three places are taken from a sibling that keeps them |
| A use doesn't end the wish | `used-counts`, `UseIgnored`: the places go that were just used |
| At a release the row is read as it was before | `row-after`, `RowBefore`: the places stay, and nothing reclaims them later |

**Tested by hand, not in CI.** Thirteen faults were put into copies of `Wished`, and Agda refused the proofs each time: a lookup or a release that leaves its wish, wishes that outlive a longer or a smaller index, two wishes of one session, a release that settles nothing, a row that counts one too few, a clear with keepers, a walk that passes over a part, a wish that ends but still counts or leaves its part, an old row that stays, and a smaller index only for those without one.

## 5. Compiled

**8,540 histories with 204,960 commands agree** with an account in Python that keeps a set of places for each entry and shares no code with the program. Compared after each command are what is told, the charge, each session's family, entry and places, each wish, and for each version how many have it, its places, and how many wish. The scan and CA33K's thrifty clears were compared with the same account. Lines are put in the order of names first, since a map and a list have different orders.

The account also checks that no places wait: in 5,037 states all sessions with a version wish, and nothing can go. If a second wish counts beside the first, the sessions are others in 501 histories.

**The work,** counted. Names are nodes met by searches and changes in maps. Scan counts sessions, wishes and names met in lists:

| Sessions | History | Way | Names | Common part | Scan |
| ---: | --- | --- | ---: | ---: | ---: |
| 256 | 2,048 clears, a sibling keeps the index | Scan | 0 | 0 | **66,609,279** |
| | | **Maps** | **70,017** | 0 | 0 |
| | | Thrifty | 19,240 | 0 | 0 |
| | 8 rounds with a last release | Scan | 0 | 0 | 46,582,769 |
| | | **Maps** | 80,675 | 4,088 | 0 |
| | All ask, for two sides, and 2,048 more | Scan | 0 | 0 | 1,119,491 |
| | | Maps | 79,466 | **1,051,137** | 0 |
| 4,096 | The same | Maps | 311,406 | **16,787,457** | 0 |

**Times** in ms, medians of seven rounds after a warm-up, interleaved, with a new process for each history. The scan isn't run with 4,096 sessions, since it compares each holder with each session that asks.

| Sessions | History | Scan | Maps | Thrifty |
| ---: | --- | ---: | ---: | ---: |
| 2 | 2,048 clears, a sibling keeps the index | 7 | 7 | 7 |
| | 1,024 rounds with a last release | **24** | **32** | 15 |
| | 1,024 times a clear and a lookup | 9 | 10 | 9 |
| 32 | 2,048 clears, a sibling keeps the index | 18 | 8 | 8 |
| | 64 rounds with a last release | 17 | 11 | 8 |
| | 1,024 times a clear and a lookup | 10 | 9 | 9 |
| 256 | 2,048 clears, a sibling keeps the index | 413 | 8 | 9 |
| | 8 rounds with a last release | 303 | 10 | 9 |
| | 1,024 times a clear and a lookup | 19 | 11 | 10 |
| | Many families: an index, a clear, a release | 14 | 14 | 13 |
| | All ask, for two sides, and 2,048 more | 32 | 20 | 9 |
| 4,096 | 2,048 clears, a sibling keeps the index | | 24 | 23 |
| | One round with a last release | | 38 | 33 |
| | 1,024 times a clear and a lookup | | 30 | 29 |
| | Many families: an index, a clear, a release | | 299 | 289 |
| | All ask, for two sides, and 2,048 more | | **192** | 45 |

With two sessions, the maps are slower than the scan where an index is given back in each round. The thrifty way is faster there because it gives nothing back.

**Retained wishes, measured apart.** All but one session ask, and that one keeps the index and makes 2,048 lookups. So the wishes stay to the end. Thrifty clears leave the same sessions and index and no wishes, and the difference is what the wishes take:

| Wishes that stay | Part | Live with them | Without | For each wish | Time with them | Without |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 255 | The whole index | 165 KB | 149 KB | 62 bytes | 14 ms | 14 ms |
| 255 | Eight keys down | 263 KB | 149 KB | 447 bytes | 15 ms | 14 ms |
| 4,095 | The whole index | 1,376 KB | 1,051 KB | **79 bytes** | 64 ms | 61 ms |
| 4,095 | Eight keys down | 2,976 KB | 1,051 KB | **470 bytes** | 79 ms | 76 ms |

The wishes of 4,096 sessions take 4,096 nodes. A longer way down costs its bits. Live data here are the median of nine collections near the end of the lookups, with a collection every 64 KB, in one more run.

The largest live data of a whole run are the same as with thrifty clears, since reading the history takes more than the wishes: at most 7.8 MB. Starting and stopping alone take 0.6 ms. No run was stopped. Ranges, allocation and the times with the charge told are in [`times.txt`](../../agda/ca33s/times.txt), the counts in [`recorded.txt`](../../agda/ca33s/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca33s/raw.csv).

## 6. Limits

- **When all wish for parts that lie apart, each clear walks through all of them.** To keep the common part in each node of the map would make that one path. It wasn't built, since such wishes are unusual, and each change of a wish would then compute common parts.
- CA33L's own limits stay: a clear that is granted isn't always a gain, the rest of a larger wish is lost when a common part goes, and ways that differ only at a key that no path draws count as lying apart. So "nobody keeps" in `nothing-left-over` is about ways, not about sets of places. In the 8,540 histories 49 wishes or releases met that difference.
- Handing an index out still passes over the family.
- That a search is short is proved by CA33K for sessions. For the maps of wishes no bound on the nodes is proved, only on the wishes.
- Counts, times and memory are measured, not proved.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the eight modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca33s/run.py record'`, then `measure 7 agda/ca33s/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca33s/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca33s/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 881f1fa227d1d0279b638cf28098b3662df3754a` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** the counts, memory and times. **Trusted for section 5 only:** the reader of histories, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin. The driver has one postulate, for input and output. There are no unresolved assumptions.

## 8. Recommendation

1. **Use this in place of CA33L's scan** from about 32 sessions in a family. Below that, either will do.
2. The choice between remembered and thrifty clears is now one of policy, not of upkeep: remember where sessions are independent and room is short.

No decision of Tim's is needed for this step to land.
