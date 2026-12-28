# Report: step CA31L (one common index for the forks of a request)

28 December 2026 · Claude for Timothy Barbour · Brief: CA31L in `doc/TASK-AGDA-CA31.md` (PR 1259) · Builds on [CA30K](REPORT-CA30K.md) · Trace [`doc/trace/CA31L.md`](../trace/CA31L.md) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` · Sources [`agda/clients/CA31L/`](../../agda/clients/CA31L), [`agda/test/refused/CA31L/`](../../agda/test/refused/CA31L), [`agda/ca31l/`](../../agda/ca31l)

## 1. Answer

**One index can serve all sessions that were forked from one request, whenever they were forked.** When one of them needs a longer index, all of them get it. As long as nobody clears a part, a family of sessions has one index (`united`). It stays within the budget (`within`), and what is told is what CA30K tells (`as-in-CA30K`).

**So it no longer matters whether a caller asks before it forks.** 32 sessions with 256 keys, the last ones drawn, and 64 numbers:

| Forked before any number was asked | One index for all | CA30K |
| --- | ---: | ---: |
| All ask the same number: budget needed | 256 | 8,192 |
| … time with a budget of 2,048 | 19 ms | 372 ms |
| Each asks one of its own: places charged | 264 | 8,192 |
| … time with a budget of 2,048 | 18 ms | 367 ms |

**Sessions that were opened independently share nothing,** also if their requests and all their answers look the same. The pool never compares requests or answers.

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

A family is a session that was opened, and all that were forked from it, directly or not. It has the name of the first one, and names are never given twice.

When a session needs places that its index lacks, the longer index is a new entry. **It is given to each member of the family that has the entry that was extended, or none.** The first ones had the same places, and the others had nothing to lose. Both are seen from identities, without a look into any index.

The longer index is kept if it fits beside the entries that remain. The one that was extended isn't counted, since nobody keeps it. If there is no room, the number is answered and nothing changes. All else is as in CA30K, but nobody gives up places for another family.

**When a conflict arises.** Only a clear makes one. The member that clears a part gets a smaller index of its own, and the others keep the whole one. If both are extended later, neither need serve for the other. Then both are kept and charged.

## 3. What is proved

For all requests, fuels and earlier decisions, repeated keys included, any slots and budget, and any history:

| Statement | Name |
| --- | --- |
| **The entries, each counted once, have at most as many places as the budget, and there are at most as many sessions as slots** | `within` |
| **What is told is what CA30K's pool tells,** at any two budgets and with any rule there. So each number is CA25F's selection from the start | `as-in-CA30K`, `as-expected` |
| **Without a clear, all members of a family have the same index** | `united` |
| Members of one family have the same request, and an entry belongs to one family only | `Akin`, `Sound.kin` |
| Whoever gets the longer index had the same places as the one that asked, or none | `loses-nothing` |
| After it, the charge is the places of the longer index and what the others keep | `given-charge` |

And about two indexes of one request, whatever pool they are in:

| Statement | Name |
| --- | --- |
| The index after a number has all places of the one before it | `grows`, `request-serves` |
| An index with all places of another one needs no more new places for any number | `cheaper`, `serves-cheaper` |
| **Of two extensions of one index, the first one, asked the second number too, has all places of both** | `rebuilt` |
| That one and the index that they began with have together no more places than both extensions | `rebuilt-few` |

That the places in memory are at most the charge is measured, not proved.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| Four cold forks, with room for six places | One index for all, with three places and then five. CA30K has two entries, and the others have none | `cold-family` |
| A hot prefix, and one session goes on | Five places are charged, in CA30K eight | `goes-on` |
| A fork of a fork, and the first session is released | They are still one family | `descendants` |
| **The same request is opened twice** | The answers are the same. Two entries, both charged | `apart` |
| **A member clears for itself and grows again** | Both indexes are kept and charged. Without room for both the number is answered and not kept | `both-kept` |
| **Two extensions, for numbers 0 and 5** | Each lacks two places for the other's number. The rebuilt index has five places and lacks none, against six for both | `conflict` |
| No slot, no budget, names that nobody has | As in CA30K | `edges` |

**Wrong ways,** each with a passing neighbour:

| Wrong | Refuted by |
| --- | --- |
| Two sessions are taken for one family since their answers were the same so far | `same-so-far`, `AlikeSoFar`: both said 10, and then one says 11 instead of 12 |
| One extension is given to those that have another one | `conflict`, `NeitherServes`: a place is lost |
| What the others keep isn't counted | `forgotten`, `OthersForgotten`: six places with a budget of five |

**Tested by hand, not in CI.** Eight faults were put into copies of `Common`, and Agda refused the proofs each time: a new session joins an old family, every family is served, a member with another index is served, the others aren't counted, a longer index under the old identity, a counter that doesn't go on, a wrong name for a member that is served, and a fork that begins a family.

## 5. Compiled

**8,540 histories with 204,960 commands agree** with an account in Python that lists the assignments and keeps a set of places for each entry. Compared are everything that is told, after each command the charge and each session's family, entry and places, and the distinct places in memory at the end. CA30K's pool tells the same. In them 7,146 longer indexes are kept. They also serve 1,559 sessions that had none and 886 that had the older one. 403 members keep an index of their own after a clear. 1,942 sessions of other families about the same request keep theirs.

**256 keys, 16 paths of which 12 win, 32 sessions, 64 numbers.** Times are medians of seven rounds after a warm-up, interleaved, with a new process for each history:

| History | Budget | Paths looked at | | Charged at the end | | Time, ms | |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| | | **Families** | CA30K | **Families** | CA30K | **Families** | CA30K |
| **Last keys drawn** | | | | | | | |
| Cold forks, the same number | 256 | 6,594 | 415,422 | 256 | 256 | 19 | 392 |
| | 16,384 | 6,594 | 211,008 | 256 | 8,192 | 18 | 224 |
| Cold forks, a number of its own | 2,048 | 6,712 | 369,320 | 264 | 2,048 | 18 | 367 |
| | 16,384 | 6,712 | 211,024 | 264 | 8,192 | 19 | 214 |
| One number first, then the same | 256 | 6,594 | 6,594 | 256 | 256 | 20 | 19 |
| One number first, then one of its own | 2,048 | 6,712 | 7,390 | 264 | 1,806 | 19 | 22 |
| Opened 32 times, the same number | 2,048 | 369,264 | 369,264 | 2,048 | 2,048 | 414 | 446 |
| **First keys drawn** | | | | | | | |
| Cold forks, the same number | 256 | 1,044 | 65,772 | 256 | 256 | 9 | 13 |
| Cold forks, a number of its own | 256 | 60,817 | 65,933 | 256 | 256 | 12 | 12 |
| | 2,048 | 28,566 | 58,669 | 2,028 | 2,048 | 11 | 12 |
| | 16,384 | 12,207 | 33,484 | 3,039 | 8,192 | 11 | 12 |
| One number first, then one of its own | 16,384 | 12,207 | 30,866 | 3,039 | 15,055 | 10 | 12 |

**Sessions that go their own ways gain too.** With the first keys drawn nearly all of each way is new. CA30K charges 15,055 places, of which 7,680 are in memory. One index for all has 3,039, all in memory and each charged once. The times hardly differ there, since little work is done for a place.

**Independent sessions gain nothing, and lose nothing.** The paths looked at and the charge are equal, and the times don't differ beyond the ranges.

**In all these histories what is charged is what is in memory.** Only a clear makes a difference: over the random histories 11,648 places are charged and 11,478 are in memory.

Starting and stopping alone take 0.79 ms. No run was stopped or skipped. The largest live data are 2.75 MB for families and 3.26 MB in all. All loads and ranges are in [`times.txt`](../../agda/ca31l/times.txt), the counts in [`recorded.txt`](../../agda/ca31l/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca31l/raw.csv).

## 6. Limits

- **One index for all is kept whole or not extended at all.** If it has no room for a session's number, that session has no other index to fall back on. In CA30K it could have a small one of its own, if there is room for that.
- **A member that cleared stays apart.** It doesn't come back to the family's index, also if that has all it asks for.
- A session that begins a family again with the same request shares nothing with the first one. A caller who wants to share must fork.
- No rule gives up places for another family. The budget goes to those who ask first.
- The charge is computed from all sessions, as in CA30K, and its cost grows with the square of the slots.
- The budget doesn't count the request, the lengths of paths, the sessions themselves, or old pools that a caller keeps.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca31l/run.py record'`, then `measure 7 agda/ca31l/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca31l/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca31l/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** entries, memory and times. **Trusted for section 5 only:** the reader of histories, Agda's compiler, GHC, its compact regions and the Python account.

No module of this step declares a primitive or binds a builtin. The two drivers have one postulate each, for input and output.

## 8. Recommendation

1. **Prefer this pool to CA30K's if sessions are forked.** It tells the same. In every history measured it charged at most as much at budgets that hold all entries, and looked at no more paths at any budget.
2. **CA30K's advice to ask once before forking is no longer needed.**
3. **Fork, and don't open again, if two sessions are about one request.** That is the only way in which the pool learns it.
4. **Keep both indexes after a conflict.** It needs a clear, and the member that cleared asked for less. If it should come back, `rebuilt` says that one index can serve both.

No decision of Tim's is needed for this step to land.
