# Report: step CA33L (clears that are remembered)

29 December 2026 · Claude for Timothy Barbour · Brief: CA33L in `doc/TASK-AGDA-CA33.md` (PR 1378) · Builds on [CA32L](REPORT-CA32L.md) · Trace [`doc/trace/CA33L.md`](../trace/CA33L.md) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` · Sources [`agda/clients/CA33L/`](../../agda/clients/CA33L), [`agda/test/refused/CA33L/`](../../agda/test/refused/CA33L), [`agda/ca33l/`](../../agda/ca33l)

## 1. Answer

**Each session can ask for a clear on its own, and it is made as soon as nobody keeps the index any more.** A clear is now a wish: this session gives up this part of the index that it has now. The wish is bound to that version. When each session that has the version wishes, the part that all of them give up goes. The last wish can do that, and so can the release of the last session that kept the version.

| Proved for any history | Name |
| --- | --- |
| When the last session that keeps a version is released, the common part goes at once, and the charge is less | `last-one-goes` |
| Each session that had this version wished it, and whoever has another version keeps it | `Given-back` |
| Each wish is about the version that its session has now. There are at most as many wishes as sessions | `remembered` |
| What is told is what CA31L tells, at any two budgets, and the budget is kept | `as-in-CA31L`, `within` |

**It repairs CA32L's bad case, and it has one of its own.** 256 sessions, replies only:

| History | For itself (CA31L) | Thrifty (CA32L) | Remembered |
| --- | ---: | ---: | ---: |
| One asks, all siblings go, another family needs the room | 42 ms | 625 ms | **41 ms** |
| All ask, then 2,048 lookups | 250 ms, 16,384 places | 48 ms, 64 places | 73 ms, 64 places |
| 2,048 clears while a sibling keeps the index | 568 ms | 22 ms | **248 ms** |
| **512 times: a fork, a clear, the fork goes, the index is wanted again** | 175 ms | **17 ms** | **178 ms** |

In the last history the wish is granted each time, and the 64 places are made again each time. CA32L never clears there, which happens to be right.

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

A wish has a session, a version (the entry that the session had when it asked) and a part. A session has at most one, its newest.

| Event | Effect on wishes |
| --- | --- |
| A session asks for a clear | Its earlier wish is replaced. If everybody with the version wishes now, the common part goes |
| **A session looks up** | Its wish ends, also if it finds all it needs |
| A lookup makes a longer index | All wishes about the old version end |
| A part is given back | The same: the smaller index is a new version |
| A session is released | Its wish ends. If everybody left with its version wishes, the common part goes |
| A session is forked | The new one has no wish, so it keeps the version |

**The common part.** A part is named by a way down the index. If one part lies in the other, the inner one is common. If they lie apart, nothing goes until somebody changes their mind or leaves.

**When a clear is made is CA32L's own rule** (`keepers`, `clearing`), used as it is: nobody keeps the version, and the smaller index has fewer places. The smaller one goes to all of the family that had the version, or no index.

## 3. What is proved

For all requests, fuels and earlier decisions, any slots and budget, and any history:

| Statement | Name |
| --- | --- |
| The pool is as sound as CA31L asks for, and wishes are bound to versions | `step-sound`, `steps-sound` |
| **At most the budget is charged,** and there are at most as many sessions as slots | `within` |
| **The same words as in CA31L,** at any two budgets | `as-in-CA31L` |
| **Each wish's session is there and still has the version,** no session has two, and there are at most as many wishes as sessions | `remembered`, `few-wishes` |
| **After a clear or a release, either nothing more changes, or the charge is less,** all that had the version wished the part, others keep theirs, and the wishes about it are gone | `settle-sound`, `Given-back` |
| What goes lies inside the part of each wish | `agreed-inside` |
| **If all wish, and the common part has places, it goes** | `given-back-when` |
| **So it goes at the release of the last session that kept the version** | `last-one-goes` |
| After a lookup its session has no wish | `used-again` |
| **Without siblings, a clear leaves the same pool as CA32L's** | `as-thrifty` |

`last-one-goes` compares with the pool right after the release, so the gain is on top of what the release itself frees.

**A conjecture that failed.** One might expect that wishes never charge more than CA32L does. That is false. Freed places can be taken by another family that CA32L would have turned away: four places are charged against three in `not-always-less`. What holds is the statement for each step above.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| **CA32L's clear that came too early** | Made when the sibling goes. The same charges as a clear in time | `early` |
| Three sessions ask one after the other | The last one frees all. CA32L frees nothing | `one-by-one` |
| Two sessions give up the same side | One place is left. CA31L's two copies have two | `one-part` |
| **The session looks up before the sibling goes** | Its places stay. If the sibling looks up instead, they go | `used-first` |
| **The index gets longer before the release** | The wish has ended, and the new index stays | `replaced` |
| A fork after the wish | The new session keeps the version until it goes | `forked-later` |
| **Two families, both with wishes** | Only the version of the released session goes | `other-family` |
| **Wishes for different sides** | Nothing goes, until one changes its mind or leaves | `apart` |
| One part inside the other | The inner one goes, and the rest of the larger wish is lost | `nested` |
| No index, an empty one, names that nobody has | Nothing changes, or refused | `edges` |

**Wrong ways,** each with a passing neighbour:

| Wrong | Refuted by |
| --- | --- |
| A wish knows its session, but not its version | `version-counts`, `StaleWish`: an index is cleared for which nobody asked |
| A wish outlives the next lookup | `use-counts`, `UsedAgain` |
| The newest wish decides | `all-count`, `ApartFrees`: a side goes that one session never gave up |

**Tested by hand, not in CI.** Twelve faults were put into copies of `Wishes`, and Agda refused the proofs and the controls each time: a lookup that keeps its wish, a longer or a smaller index that keeps the old wishes, askers about any version, a part that goes though the parts lie apart, the larger part instead of the inner one, a clear with keepers, a release that settles nothing, one that leaves its wish, two wishes of one session, an old identity, and another version replaced.

## 5. Compiled

**8,540 histories with 204,960 commands agree in all three ways** with an account in Python that keeps a set of places for each entry. Compared are what is told, the charge, each session's family, entry and places, and each wish, after each command. The words are the same in all three ways. The account also finds the common part as an intersection of sets of places, and it is what goes. A wish without its version is noticed in 187 histories.

**Places given back** by clears and releases in these histories:

| Way | Given back | Beside remembered: charged less / more / the same, after how many commands |
| --- | ---: | --- |
| For itself (CA31L) | 11,593 | 5,570 / 1,713 / 197,677 |
| Thrifty (CA32L) | 8,423 | 1,726 / 21 / 203,213 |
| **Remembered** | **9,084** | |

CA31L gives most back because it first makes copies, which cost places. Wishes charge less than CA31L in most commands where they differ. They charge less than CA32L in 1,726 and more in 21. 232 clears and 13 releases give back what several sessions had, and 197 releases what a single one had. 1,952 wishes end by a lookup, 1,059 by a release, and 242 because the version was replaced.

**What is remembered:** a wish is there after 14,834 of the commands, 18,569 added up. The histories of the table below remember up to 255.

**The work,** counted. Keepers are sessions met by the count of those that keep a version. Names are comparisons with those that ask:

| 256 sessions | Way | Keepers | Names | Wishes met | Paths |
| --- | --- | ---: | ---: | ---: | ---: |
| One asks, the siblings go, another family | Thrifty | 256 | 255 | 0 | **3,282,498** |
| | Remembered | 33,152 | 65,536 | 3,585 | 3,204 |
| 2,048 clears, a sibling keeps the index | Thrifty | 524,288 | 522,240 | 0 | 1,602 |
| | **Remembered** | 526,336 | **64,607,488** | 1,475,455 | 1,602 |
| 512 forks, clears, releases and lookups | Thrifty | 131,072 | 512 | 0 | 1,602 |
| | Remembered | 262,656 | 2,048 | 7,169 | **821,826** |

Each clear or release passes over all sessions and compares each holder with each asker, up to n² steps. This is the scan that CA33S replaces.

**Times** in ms, medians of seven rounds after a warm-up, interleaved, with a new process for each history. In brackets the charge is told before each reply:

| Sessions | History | For itself | Thrifty | Remembered |
| ---: | --- | ---: | ---: | ---: |
| 2 | All ask, then 2,048 lookups | 37 (38) | 36 (36) | 36 (36) |
| | One asks, the sibling goes, another family | 36 (36) | 625 (625) | 36 (37) |
| | 2,048 clears in vain | 7 (8) | 7 (7) | 7 (7) |
| | 1,024 times a clear and a lookup | 316 (319) | 21 (22) | 20 (21) |
| | 512 forks, clears, releases, lookups | 167 (167) | 14 (14) | 168 (169) |
| 32 | All ask, then 2,048 lookups | 49 (61) | 37 (40) | 37 (41) |
| | One asks, the siblings go, another family | 37 (38) | 624 (628) | 36 (38) |
| | 2,048 clears in vain | 20 (32) | 9 (11) | 17 (18) |
| | 1,024 times a clear and a lookup | 333 (347) | 22 (24) | 22 (25) |
| | 512 forks, clears, releases, lookups | 168 (170) | 14 (16) | 169 (171) |
| 256 | All ask, then 2,048 lookups | 250 (886) | 48 (69) | 73 (89) |
| | One asks, the siblings go, another family | 42 (44) | 625 (628) | 41 (46) |
| | 2,048 clears in vain | 568 (1,100) | 22 (39) | 248 (265) |
| | 1,024 times a clear and a lookup | 869 (1,390) | 29 (48) | 33 (51) |
| | 512 forks, clears, releases, lookups | 175 (192) | 17 (30) | 178 (195) |

Live data are the same as CA32L's, at most 1.8 MB, and 2.8 MB for CA31L's 256 indexes. They are the largest seen in one more run with frequent collections. A first version kept up to 13 MB, since the list of wishes wasn't made up while nobody read it, and so old versions stayed. `with-wishes` repairs that. Starting and stopping alone take 0.5 ms. No run was stopped or skipped. Ranges and allocation are in [`times.txt`](../../agda/ca33l/times.txt), the counts in [`recorded.txt`](../../agda/ca33l/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca33l/raw.csv).

## 6. Limits

- **A clear that is granted isn't always a gain.** If the index is wanted again, it is made anew.
- When a common part goes, the version is replaced, and the rest of a larger wish is lost (`nested`). The brief asks that a wish expires on replacement. The session can ask again.
- A session has one wish. To give up two sides it must ask for the whole index, or ask twice when it is alone.
- **Two ways can differ only at a key that no path draws.** Then they lead to the same places, but count as lying apart. In the 8,540 histories this happens 49 times. It is safe, since only less is given back.
- A wish that would give nothing back stays until the session uses the index or goes. `remembered` bounds them.
- The reply `cleared` doesn't say whether places were given back, so that the words stay CA31L's.
- Counts, times and memory are measured, not proved.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the six modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca33l/run.py record'`, then `measure 7 agda/ca33l/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca33l/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca33l/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 5a3df3da925f27308e7ec899c02aec2e32423e3e` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** the counts, memory and times. **Trusted for section 5 only:** the reader of histories, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin. The driver has one postulate, for input and output. There are no unresolved assumptions.

## 8. Recommendation

1. **Prefer remembered clears where sessions are independent and room is short.** They keep CA32L's sharing and don't lose a clear that came early.
2. **Keep CA32L's rule where a session asks for clears often and soon needs the index again.**
3. For large families, wait for CA33S, which can take the number of holders from the table and count wishes for each version.

No decision of Tim's is needed for this step to land.
