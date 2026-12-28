# Report: step CA32S (clears that give places back, over a map of sessions and a table)

28 December 2026 · Claude for Timothy Barbour · Brief: CA32S in `doc/TASK-AGDA-CA32.md` (PR 1315) · Builds on [CA32K](REPORT-CA32K.md) and [CA32L](REPORT-CA32L.md) · Trace [`doc/trace/CA32S.md`](../trace/CA32S.md) · Base `33ff65d11db3000fb0dd6d167f9bc39cef54593b` · Sources [`agda/clients/CA32S/`](../../agda/clients/CA32S), [`agda/test/refused/CA32S/`](../../agda/test/refused/CA32S), [`agda/ca32s/`](../../agda/ca32s)

## 1. Answer

**CA32L's clears no longer look at all sessions to find who keeps an index, and nothing that is told changes.** CA32S puts them over CA32K's map of sessions and CA31S's table of entries. The table's row says how many other sessions refer to the index. Only the sessions that the clear names are looked up.

| Proved for any history | Name |
| --- | --- |
| The same is told as by CA32L's scan of all sessions | `told-same` |
| The table's total is CA32L's charge after each act, so it is within the budget | `total-same`, `total-within` |
| What is told is CA31L's too, at any two budgets | `as-in-CA31L` |
| A search for a name stays short, and the map small, as in CA32K | `searches-short`, `map-small` |

**It pays with many sessions, if clears are in vain or lookups follow.** Times in ms for 4,096 sessions, replies only. In the first four histories all sessions are one family. In the last one each is a family of its own:

| History | Map and table | List of all sessions (CA32L) |
| --- | ---: | ---: |
| 2,048 clears, each by one session, in vain | 26 | 468 |
| 16 clears that name all but one, in vain | 153 | 998 |
| One clear by all, then 2,048 lookups | 50 | 347 |
| The siblings go one by one, with a clear after each | 59 | 475 |
| **One session grows and gives back, 1,024 times** | **618** | **574** |

A clear that does give places back still passes over all sessions, to hand out the smaller index. So the last history gains nothing. Up to 32 sessions neither way is clearly better.

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

| Question | CA32L | CA32S |
| --- | --- | --- |
| Who asks? | A search through the list | A search in the map |
| How many keep the index? | One pass over all sessions, and for each that has it a pass over the names | The row's other references, minus those of the named sessions, each looked up in the map |
| Has the smaller index fewer places? | Only if nobody keeps it | The same |
| Who gets it? | A pass over all sessions | A pass over the map |
| What is charged? | Added up from all sessions | The row is replaced, and the total with it |

**Sessions are counted, not names.** A name that was looked up is dropped from the map for the rest of the count. So a name that is given twice, or the name of the one that asks, changes nothing. The map of the pool is not touched by this.

**The new row counts the same others.** If a clear is made, nobody outside the named sessions has the old index. But members that have no index yet get the new one too, as in CA32L. So the row is counted in the pass that hands it out.

**All that the policy needs is there.** The row gives the references, and each session says its family and entry. The table alone would not be enough: it doesn't say who refers to an entry.

## 3. What is proved

For all requests, fuels and earlier decisions, any slots and budget, and any history in which both kinds of clear may stand:

| Statement | Name |
| --- | --- |
| For the session that asks, the row counts the other sessions that have its entry | `others-right` |
| **Those that keep the entry, and those counted by name, are together all that have it,** whatever names are given | `all-counted` |
| One act tells the same as CA32L's, and leaves the same sessions, a table that is right, and a sound pool | `act-same` |
| **Any history tells the same** | `told-same` |
| The total is the charge that CA32L adds up, and at most the budget | `total-same`, `total-within` |
| The words are CA31L's, at any two budgets | `as-in-CA31L` |
| A search meets at most d + 2 nodes, and the map has at most d + 1 nodes for each session, if names have at most d steps | `searches-short`, `map-small` |

The agreement goes through one relation between the two states (`Same`): CA32K's between map and list, CA31K's between table and list, and CA31L's soundness. So CA32L's own theorems, such as that the charge never grows by a clear and that a family stays united, are theorems about the same sessions here.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| **Repeated clears in vain,** by one and by two of three | No row, identity or session changes | `repeated` |
| Repeated clears by all | The first gives three places back. The others change nothing and use no identity | `given-back-once` |
| In two parts | First two places, then the last one | `in-parts` |
| **The last release,** with the same clear after each release | Three places until nobody else is left, then none. In the end no row and no node is left | `released-last` |
| A smaller index, released member by member | Its place goes with the last one | `smaller-released` |
| A clear that comes too early, and one in time | As in CA32L: the early one isn't remembered | `early-and-late` |
| **Conflicting versions,** made by CA31L's own clear | Each clear is about its own row, whoever is named beside | `conflict` |
| Names given twice, the asker's own, and names that nobody has | They count for nothing | `names-again` |
| A member without an index is in the new row | Two others, with or without an index before | `served-too` |
| Names that nobody has, no budget | Refused, or nothing changes | `edges` |

**Wrong ways,** each with a passing neighbour:

| Wrong | Refuted by |
| --- | --- |
| Names are counted, and not sessions | `twice-named`, `NamedTwice`: a session that keeps the index is overlooked |
| The new row doesn't count the others | `others-forgotten`, `OthersForgotten`: the first release takes the places off, though they are still there |
| A clear in vain helps if it is repeated | `ClearedInVain`: three places stay |

**Tested by hand, not in CI.** Ten faults were put into copies of `Indexed`, and Agda refused the proofs each time: a name that counts twice, an asker that counts as named, keepers that are ignored, named sessions that are taken for keepers, named sessions that count whatever entry they have, a new row that counts the asker, an old row that stays, an identity that isn't taken, a new row under the old identity, and a clear in vain that uses an identity.

## 5. Compiled

**8,540 histories with 204,960 acts agree** with an account in Python that keeps a set of places for each entry. Compared are what is told, by both ways, the total and every row of the table, the sessions and the size of the map, and the sessions and the charge of CA32L's list. 1,211 clears by several sessions and 1,803 by an only one give places back. 1,624 are left because another session keeps the index, and 3,566 because nothing would be given back. 537 are left right after another one that was left. 9,874 clears name somebody twice. If names are counted and not sessions, the table differs in 85 histories.

**The work of 4,096 sessions, replies only.** Names: nodes or sessions met by searches and changes under one name. Choosing: names, rows or sessions met to find who keeps an index. Passes: what is met when an index is handed out:

| History | Way | Names | Choosing | Passes |
| --- | --- | ---: | ---: | ---: |
| 2,048 clears by one session, in vain | Map | 67,611 | **4,096** | 6 |
| | List | 8,392,704 | 16,775,168 | 0 |
| 16 clears that name all but one, in vain | Map | 1,489,918 | 65,536 | 6 |
| | List | 8,207 | **134,250,496** | 0 |
| One clear by all, then 2,048 lookups | Map | 159,720 | 4,097 | 26,633 |
| | List | 8,392,705 | 8,390,656 | 8,190 |
| The siblings go, with a clear after each | Map | 143,400 | 8,192 | 9 |
| | List | 8,402,942 | 16,777,216 | 0 |
| **One grows and gives back, 1,024 times** | Map | 47,118 | 2,048 | **33,550,335** |
| | List | 6,143 | 4,194,304 | 8,382,465 |

The map's passes meet empty ends too, and go once more to count the members. That is why the last history is no faster.

**Times** in ms, medians of seven rounds after a warm-up, interleaved, with a new process for each history. In brackets the charge is told before each reply:

| Sessions | History | Map and table | List (CA32L) |
| ---: | --- | ---: | ---: |
| 2 | 2,048 clears by one session, in vain | 8 (8) | 8 (8) |
| | One grows and gives back | 22 (23) | 22 (22) |
| 32 | 2,048 clears by one session, in vain | 8 (8) | 10 (12) |
| | 16 clears that name all but one, in vain | 1.5 (1.4) | 1.1 (1.2) |
| | One grows and gives back | 26 (27) | 25 (27) |
| 256 | 2,048 clears by one session, in vain | 9 (10) | 27 (46) |
| | 16 clears that name all but one, in vain | 7 (7) | 8 (9) |
| | One clear by all, then 2,048 lookups | 15 (15) | 24 (42) |
| | The siblings go, with a clear after each | 4 (4) | 5 (9) |
| | One grows and gives back | 55 (54) | 47 (64) |
| | Each has its own index and gives it back | 26 (26) | 72 (214) |
| 4,096 | 2,048 clears by one session, in vain | 26 (30) | 468 (1,083) |
| | 16 clears that name all but one, in vain | 153 (157) | 998 (1,286) |
| | One clear by all, then 2,048 lookups | 50 (52) | 347 (955) |
| | The siblings go, with a clear after each | 59 (70) | 475 (1,365) |
| | One grows and gives back | 618 (618) | 574 (1,102) |

**Replies only: nothing old is held.** The table is brought up to date with each act, also if nobody asks for the charge. So the live data are nearly the same whether the charge is told or not. They are also close to those of the list, which has no table: 1.56 MB against 1.49 after 1,024 rounds of growing and giving back among 4,096 sessions, and at most 0.5 MB more in any history. Most of it is the text of the history and the sessions.

The last history of the table for 256 sessions wasn't run with 4,096, since CA32L's list would take about n³ steps there. Starting and stopping alone take 0.6 ms. No run was stopped or skipped. Ranges, allocation and live data are in [`times.txt`](../../agda/ca32s/times.txt), the counts in [`recorded.txt`](../../agda/ca32s/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca32s/raw.csv).

## 6. Limits

- **A clear that gives places back still passes over all sessions,** also those of other families. So does a lookup that keeps a longer index. A map for each family would limit both to the family.
- A clear that names many costs one search for each name, and a change of a temporary map. With 16 clears of 32 sessions the list is a little faster.
- The table is a list of rows. With an index for each session, finding a row passes over the rows.
- The limits of CA32L stay: a clear in vain isn't remembered, and the reply doesn't say that nothing happened.
- The policy sees references, families and places. It doesn't see when an index was used last. CA32K gave that order up, so a policy that needs it must keep it beside the map.
- `searches-short` and `map-small` are formal bounds on the map's shape. That the work of choosing is one row and the named sessions is seen in the definition and in the counts, not stated as a theorem. Times and memory are measured.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca32s/run.py record'`, then `measure 7 agda/ca32s/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca32s/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca32s/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 33ff65d11db3000fb0dd6d167f9bc39cef54593b` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** the counts, memory and times. **Trusted for section 5 only:** the reader of histories, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin. The driver has one postulate, for input and output.

## 8. Recommendation

1. **Use this pool where one owner has hundreds of sessions or more,** and the clear that names its sessions is wanted. It says the same as CA32L, and was never much slower.
2. **Keep CA32L's list for small pools.** Up to 32 sessions there is no gain that would pay for the map and the table.
3. If one more step is taken here, it should be a map for each family. It is the only part that still looks at everybody.

No decision of Tim's is needed for this step to land.
