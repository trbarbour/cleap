# Report: step CA30K (what sessions share is charged once)

27 December 2026 · Claude for Timothy Barbour · Brief: CA30K in `doc/TASK-AGDA-CA30.md` (PR 1202) · Builds on [CA29I](REPORT-CA29I.md) · Trace [`doc/trace/CA30K.md`](../trace/CA30K.md) · Base `087b1f369ed54d39dcb70968ec6951830119a4de` · Sources [`agda/clients/CA30K/`](../../agda/clients/CA30K), [`agda/test/refused/CA30K/`](../../agda/test/refused/CA30K), [`agda/ca30k/`](../../agda/ca30k)

## 1. Answer

**An index that several sessions share can be charged once.** In CA29I each session paid for all its places. Here the places of a session are an entry with an identity. After each command of any history, all entries that some session refers to have together at most the budget, each counted once (`within`). The replies are CA29I's, at any two budgets and with any two rules for who gives up places (`as-before`).

**No identity ever means something else.** What a session has under an identity that was given earlier was there before, unchanged (`never-changed`). Once nobody refers to an identity, nobody ever does again (`never-again`).

| 256 keys, last ones drawn: one number, then 31 forks, then 64 numbers | Budget needed for full speed | Time with a budget of 2,048 | Time in CA29I with 2,048 |
| --- | ---: | ---: | ---: |
| All ask the same number | 256, in CA29I 8,192 | 20 ms | 469 ms |
| Each asks one of its own | 256 are nearly enough | 24 ms | 461 ms |

**It helps only where sessions share.** Forks that begin without places and ask later make an entry each, as in CA29I. And when each session goes its own way from the first key on, 15,055 places are charged, against 15,567 in CA29I.

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

| Command | What happens to entries |
| --- | --- |
| Open | None. The session has no places |
| Fork | The new session refers to the same entry. The charge stays, so a fork never lacks room |
| Look up | If new places are needed and fit, this session gets a new entry. The others keep the old one |
| Release | The entry goes with its last reference |
| Clear | The smaller index is a new entry, if it fits. Otherwise the session has no places |

**An entry is never changed.** There is no table of entries and no stored count of references. Each session has its entry, as a value with an identity, and an entry is there as long as a session has it. So no reference can dangle, and no count can be wrong.

**A longer index costs more if others keep the old one.** Then all its places are new to the charge. A session that is alone pays only for what is added.

**The rules are CA29I's, applied to entries.** An entry that a rule names is given up by all sessions that refer to it. So its budget and its memory are both free, which wasn't so in CA29I.

## 3. What is proved

For all requests, fuels and earlier decisions, repeated keys included, any slots and budget, any rule and any history:

| Statement | Name |
| --- | --- |
| **The entries, each counted once, have at most as many places as the budget, and there are at most as many sessions as slots** | `within`, `history-kept` |
| **What is told is what an account with names and requests alone says,** with CA25F's `selected` for each number | `as-expected` |
| It is what CA29I's pool tells, but for the word on whether a fork began with places | `as-before` |
| **An entry that is found later under an earlier identity was there before, with the same request and places** | `never-changed` |
| An identity without a reference never gets one again | `never-again` |
| Sessions with the same identity have the same places, and the charge doesn't depend on their order | `Kept.alike`, `taken-splits`, `swap-two` |
| A fork adds nothing to the charge | `fork-free` |
| A release gives an entry back if it was the last reference, and nothing otherwise | `release-returns` |
| Giving up entries never raises the charge | `emptied-less` |
| The charge is never more than CA29I's for the same sessions | `never-more` |
| There are at most as many references as sessions | `references-few` |

That the places in memory are at most the charge is measured, not proved.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| Three places, then three forks, with room for three | All four sessions have them. CA29I needs room for twelve | `hot` |
| Two sessions share, and one goes on | It gets a new entry with five places, and the other keeps three. With room for seven it isn't kept | `replaced` |
| Three sessions with one entry are released one by one | The places come back with the last one | `last-release` |
| A shared entry is given up | All its sessions lose it | `given-up-by-all` |
| **A part is cleared by a session that shares** | **The charge rises from five to eight** | `cleared-dearer` |
| Cold forks, no slot, no budget, names that nobody has, a rule that clears all | As in CA29I | `many-cold`, `edges` |

**Wrong ways,** each with a passing neighbour:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| A longer index is written into the shared entry | `two-meanings`, `WrittenInto`: one identity stands for five places and for three, and three are charged | A new entry |
| An identity is given again while it is used | `charged-as-one`, `IdentityAgain`: four places held, three charged | The next identity |
| An identity is given again after the last release | `stale`: it finds an entry of another request | Nobody has it |
| Clearing always lowers the charge | `ClearIsCheaper` | The session is alone |

**Tested by hand, not in CI.** Eight faults were put into copies of `Pool`, and Agda refused `Charge` each time: a longer index under the old identity, a counter that doesn't go on, a cleared index kept without a look at the room, a limit that forgets the other entries, a shared entry given up by one session only, a reference that stays after that, an entry charged for each reference, and a fork with an identity of its own.

## 5. Compiled

**8,540 histories with 204,960 commands agree, with both rules,** with an account in Python that lists the assignments and keeps a set of places for each entry. Compared are everything that is told, the charge and the references after each command, and the distinct places in memory at the end. CA29I's pool tells the same in all of them. A shared entry that is written into is noticed in 247 histories. In 275 cases a part that was cleared raised the charge.

**How memory was counted.** As in CA28Q: a second driver copies the last pool into one of GHC's compact regions and counts the distinct objects by their addresses.

**256 keys, 16 paths of which 12 win, 32 sessions.** One number is asked, then come the forks, and then each session asks one number twice, in turn:

| History | Pool, budget, rule | Paths looked at | Charged at the end | In memory | Time, ms |
| --- | --- | ---: | ---: | ---: | ---: |
| Last keys drawn, the same number | CA30K, 256 | 6,594 | 256 | 256 | 20 |
| | CA29I, 2,048, nobody | 323,106 | 2,048 | 256 | 469 |
| | CA29I, 16,384 | 6,594 | 8,192 | 256 | 21 |
| Last keys drawn, a number of its own | CA30K, 256 | 7,486 | 256 | 256 | 23 |
| | CA30K, 2,048, nobody | 7,390 | 1,806 | 1,792 | 24 |
| | CA30K, 2,048, the oldest | 204,876 | 2,048 | 2,048 | 307 |
| | CA30K, 16,384 | 7,046 | 6,970 | 6,912 | 24 |
| | CA29I, 16,384 | 7,046 | 8,250 | 6,912 | 23 |
| First keys drawn, a number of its own | CA30K, 256 | 60,688 | 256 | 256 | 12 |
| | CA30K, 16,384 | 30,866 | 15,055 | 7,680 | 11 |
| | CA29I, 16,384 | 30,866 | 15,567 | 7,680 | 11 |
| Last keys drawn, forks first, then the same number | CA30K, 2,048, nobody | 369,264 | 2,048 | 2,048 | 536 |
| | CA30K, 16,384 | 211,008 | 8,192 | 8,192 | 310 |

**Giving up the oldest entries hurts here too.** With numbers of their own, each session drops the entry that the others still use, and the paths looked at rise from 7,390 to 204,876.

**Two entries that have parts in common are charged for them twice.** With the first keys drawn that is about half of the charge: 7,680 places are in memory, and 15,055 are charged. CA28Q makes the way down anew and shares what lies beside it.

**Slots, references and entries, each for itself.** Bytes of pools that differ in one of them, all for one request:

| Pool | Places in memory | Bytes |
| --- | ---: | ---: |
| 1 session without places | 0 | 908,928 |
| 32 sessions without places | 0 | 911,904 |
| 1 session with an entry | 256 | 932,088 |
| 32 sessions with one entry | 256 | 935,064 |
| 32 sessions with an entry each | 8,192 | 1,658,232 |

A further session takes 96 bytes, and a reference to a shared entry nothing beyond that. An entry with 256 places takes about 23 kB. The request with its list of paths takes most of the rest.

**Times** are medians of seven rounds after a warm-up, interleaved, with a new process for each history. The time is that of the whole process, and starting and stopping alone take 0.60 ms. With the first keys drawn all histories take 9 to 14 ms, so the budget hardly matters there. Where both pools look at the same paths, their times don't differ beyond the ranges. The computer was slower than on the day's earlier runs, so these times shouldn't be compared with CA29I's report.

No run was stopped or skipped. The largest live data are 1.84 MB. All loads and ranges are in [`times.txt`](../../agda/ca30k/times.txt), the counts in [`recorded.txt`](../../agda/ca30k/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca30k/raw.csv).

## 6. Limits

- **Entries are shared by forking only.** Two sessions that come to the same places by themselves have two entries.
- The budget doesn't count the request, its first list of paths, the lengths of paths, the sessions themselves, or old pools that a caller keeps. The slots bound the sessions.
- The charge is computed from all sessions at each command. Its cost grows with the square of the slots. With 32 it isn't seen in the times.
- An identity is a number inside the pool. A caller is told names of sessions, and no identities.
- The compiled program may hold unevaluated work for a time. The bound is about the values.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the six modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca30k/run.py record'`, then `measure 7 agda/ca30k/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca30k/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca30k/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 087b1f369ed54d39dcb70968ec6951830119a4de` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** entries, memory and times. **Trusted for section 5 only:** the reader of histories, Agda's compiler, GHC, its compact regions and the Python account.

No module of this step declares a primitive or binds a builtin. The two drivers have one postulate each, for input and output.

## 8. Recommendation

1. **Prefer this pool to CA29I's.** It tells the same, never charges more for the same sessions, and forks are free.
2. **Still ask once before you fork.** Only then is there something to share.
3. **Let nobody give up entries while sessions share one.** The rule by last use doesn't see how many refer to an entry. A rule that does would need the number of references, which `Policy` isn't told yet.
4. **If cold forks matter, study one entry for all sessions about one request.** The replies don't depend on the places, so a longer index could serve all of them at once. The theorems on replies would hold without change.

No decision of Tim's is needed for this step to land.
