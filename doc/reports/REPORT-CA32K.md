# Report: step CA32K (finding a session by its name)

28 December 2026 · Claude for Timothy Barbour · Brief: CA32K in `doc/TASK-AGDA-CA32.md` (PR 1315) · Builds on [CA31S](REPORT-CA31S.md) · Trace [`doc/trace/CA32K.md`](../trace/CA32K.md) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` · Sources [`agda/clients/CA32K/`](../../agda/clients/CA32K), [`agda/test/refused/CA32K/`](../../agda/test/refused/CA32K), [`agda/ca32k/`](../../agda/ca32k)

## 1. Answer

**A private map from names to sessions can take the place of the list.** For any history it tells the same as CA31S, command by command, and has the same table of entries (`told-same`, `tables-same`). So replies, refusals, new names and charges are unchanged.

**A search has as many steps as the name has binary digits,** also for a name that nobody has (`searches-short`). Sessions that were released leave nothing behind in the map (`map-small`).

**It helps with many sessions, and most in one large family.** 2,048 lookups about a small index with eight keys:

| 4,096 sessions, replies only | Map | List (CA31S) |
| --- | ---: | ---: |
| One family, cold forks | 70 ms | 428 ms |
| Lookups of names that nobody has | 53 ms | 449 ms |
| 2,048 times a fork and its release | 39 ms | 243 ms |
| Each opened for itself | 798 ms | 817 ms |

If each session needs its own index, a pass over all sessions for each longer index costs far more than the searches. The map doesn't remove that pass, and the last row shows it. With 1 and 32 sessions there is no difference.

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

A name is written as a path of bits, and its session stands where the path ends: 0 at the root, 1 and 2 one step below, 3 to 6 two steps below. The path depends on the name only, so nothing is balanced or moved. A branch without a session is removed.

| Command | Map | List |
| --- | --- | --- |
| Find the session | Along the path | Over the sessions before it, or over all if there is none |
| Is there a free slot? | The number of sessions is kept | The sessions are counted |
| Fork, open, release, clear | One change along the path | One change at the front |
| Look up, nothing new needed | No change | The session moves to the front |
| **Look up, longer index** | A pass over all sessions | A pass over all sessions |

**What is given up:** the list keeps the sessions in the order of their last use, and the map doesn't. No command of CA31S reads that order. A policy that gives up the session that was used least recently would need it.

## 3. What is proved

For all requests, fuels and earlier decisions, any slots and budget, and any history:

| Statement | Name |
| --- | --- |
| **What is told is the same as CA31S's after each command** | `told-same` |
| **The table is the same:** identities, references, places and total | `tables-same` |
| So the replies and the charge are CA31L's | `replies-same`, `charge-same` |
| Under each name stands the list's session with this name, and under no other name anything | `alongside`, `Stands` |
| Different names have different paths | `same-name` |
| **Bound on a search:** if no name above `greatest d` (2, 6, 14, 30 and so on) was given, each search meets at most d + 2 nodes, for any name | `searches-short` |
| **Bound on the map:** it has at most d + 1 nodes for each session that is left | `map-small` |

**The pass over the family is bounded apart.** It visits each node and each end once to hand out the longer index, and once to count its members. That is read off `each` and `total`, and with `map-small` it is a matter of the sessions that are left, not of those that were released. It happens only when a longer index is kept.

By `tables-same`, CA31S's theorems on the table hold here too: an identity that went is never given a row again, and the total is within the budget.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| Cold and hot forks, a growth that fails, a member that clears for itself | Words and rows are CA31S's | `same-words`, `same-rows` |
| Release at the last reference | The row goes with the last one and not before | `last-reference` |
| A longer index | It goes to the sibling, and not to a member that cleared | `members-served` |
| **Twenty forks that are released, and one that stays** | Two sessions, five nodes. After the last release there is no node | `sparse-map` |
| **Names that nobody has:** released, never given, far too large, between two sessions | Nobody is found, and name 1,000 meets two nodes | `nobody-there` |
| Each command about such a name | Refused, and the pool stays | `refused-names` |
| A new session after a release | It gets a new name | `fresh-again` |
| No slot, no budget | As in CA31S | `edges` |

**Wrong ways,** each with a passing neighbour:

| Wrong | Refuted by |
| --- | --- |
| A release empties the node and leaves its branch | `branches-left`, `BranchLeft`: 20 nodes without a session |
| The session that asks is counted among the other references | `asker-counted`, `AskerCounted`: five places are charged after both releases |
| Paths have at most two steps | `one-place`, `ShortPath`: 3 finds the session of 7 |

**Tested by hand, not in CI.** Ten faults were put into copies of `Index` and `Named`, and Agda refused the proofs each time: the three above, a longer index that only the asker gets, a fork with its origin's name, a release that leaves the session, one that leaves the number of sessions, a decision that reads the total with the older row, a root that is overlooked, and a pass that leaves out one side.

## 5. Compiled

**8,540 histories with 204,960 commands agree** with an account in Python that keeps a set of places for each entry. Compared are what is told and each row of the table, for the map and the list, and for the map each session with its family, entry and places, and the number of nodes. The account finds that number by listing the beginnings of the names' digits. Among the commands are 8,415 lookups of a released name and 15,855 of a name that wasn't given. A table that counts the session that asked is noticed in 3,962 histories.

**The work.** Searches are how often a node or session, or an end, is met by a search for a name. Changes are the nodes met by a change under one name. Passes are those over all sessions for a longer index:

| Slots | History | Map: searches | Map: changes | Map: passes | List: searches | List: passes |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 256 | One family, cold | 16,473 | 3,567 | 6,139 | 557,439 | 3,066 |
| 1,024 | One family, cold | 28,707 | 18,400 | 24,567 | 2,622,975 | 12,282 |
| | Each opened for itself | 27,684 | 18,400 | 4,196,331 | 2,621,952 | 2,096,128 |
| 4,096 | One family, cold | 69,658 | 90,061 | 98,291 | 12,589,055 | 49,146 |
| | One name of eight stays | 518,047 | 917,311 | 81,972 | 12,646,386 | 40,956 |
| | Names that nobody has | 75,790 | 90,061 | 6 | 16,785,408 | 1 |
| | A fork and its release | 32,767 | 92,162 | 6 | 12,285 | 1 |
| | Each opened for itself | 65,563 | 90,061 | 33,558,503 | 12,584,960 | 16,775,168 |

The passes are about twice as many for the map, partly because its ends are counted and the list's aren't when the index is handed out. In the row with forks and releases the list searches less, since the session that is wanted stands near the front. It is slower all the same: it counts its sessions before each fork, which isn't in this table.

**Times** in ms, medians of seven rounds after a warm-up, interleaved, with a new process for each history. In the last two columns the charge is told before each reply:

| Slots | History | Map | List | Map, charge told | List, charge told |
| ---: | --- | ---: | ---: | ---: | ---: |
| 1 | Opened | 14 | 13 | 13 | 13 |
| 32 | One family, cold | 15 | 15 | 16 | 16 |
| | Each opened for itself | 16 | 16 | 16 | 17 |
| 256 | One family, cold | 17 | 28 | 19 | 29 |
| | Each opened for itself | 34 | 39 | 36 | 41 |
| | Names that nobody has | 10 | 19 | 11 | 19 |
| 1,024 | One family, cold | 26 | 77 | 26 | 80 |
| | Each opened for itself | 142 | 158 | 143 | 161 |
| | Hot forks that each clear | 177 | 209 | 190 | 214 |
| | One name of eight stays | 162 | 248 | 182 | 264 |
| | Names that nobody has | 16 | 61 | 17 | 63 |
| | A fork and its release | 21 | 46 | 24 | 48 |
| 4,096 | One family, cold | 70 | 428 | 83 | 433 |
| | Each opened for itself | 798 | 817 | 825 | 835 |
| | Hot forks that each clear | 1,399 | 1,688 | 1,435 | 1,703 |
| | One name of eight stays | 1,541 | 2,498 | 1,867 | 2,857 |
| | Names that nobody has | 53 | 449 | 79 | 452 |
| | A fork and its release | 39 | 243 | 45 | 243 |

With 32 slots the ranges overlap in all histories, and also for 4,096 sessions that are each opened for themselves. Telling the charge changes little, since both ways have it in the table.

**In long histories, printing is a large part of both times.** The driver joins its answers from the right, so it copies what comes after each line. With one name of eight kept among 4,096 there are 67,571 commands, and both ways allocate more than 27 GB. The difference between the ways isn't touched by this, but their ratio is.

**Memory:** live data are within 0.4 MB of the list's in all histories, and 14.2 MB at most. Starting and stopping alone take 0.69 ms. No run was stopped or skipped. Ranges, allocation and live data are in [`times.txt`](../../agda/ca32k/times.txt), the counts in [`recorded.txt`](../../agda/ca32k/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca32k/raw.csv).

## 6. Limits

- A longer index still costs a pass over all sessions, not only over its family. A map for each family would bound that by the family, and wasn't tried.
- The table of entries is CA31S's list of rows. A change of a row passes over the rows before it.
- The bound on searches grows with the names that were ever given, by one step whenever their number doubles. Names aren't given again, so that they stay fresh.
- `searches-short` counts the nodes that `met` visits, which follows `find` step by step. Arithmetic on names isn't in it. Counts, times and memory are measured, not proved.
- The order of last use is lost (section 2).
- A caller who builds a map by hand gets no theorem. `Stands` says what is asked of one.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the seven modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca32k/run.py record'`, then `measure 7 agda/ca32k/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca32k/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca32k/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base be9e3a710e05983cd126d2d6187236abf04083e6` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** the counts, memory and times. **Trusted for section 5 only:** the reader of histories, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin. The driver has one postulate, for input and output.

## 8. Recommendation

1. **Use the map if there may be some hundred sessions or more.** It was never clearly slower, and is about six times as fast for a family of 4,096.
2. **For up to about 32 sessions the list is enough,** and it is the simpler definition. The theorems connect the two, so nothing has to be proved again.
3. **If a policy needs the order of last use, keep that order beside the map** and not in it.
4. **The pass over all sessions is what is left** where sessions need indexes of their own. A map for each family is the next thing to try there.

No decision of Tim's is needed for this step to land.
