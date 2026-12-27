# Report: step CA28H (what repeated scans and counts cost in selecting by number)

27 December 2026 · Claude for Timothy Barbour · Brief: CA28H in `doc/TASK-AGDA-CA28.md` · Trace [`doc/trace/CA28H.md`](../trace/CA28H.md) · Base `6e98e1c3dd945540de99df884d82dddcf21c889b` · Sources [`agda/clients/CA28H/`](../../agda/clients/CA28H), [`agda/test/refused/CA28H/`](../../agda/test/refused/CA28H), [`agda/ca28h/`](../../agda/ca28h)

## 1. Answer

**The first count of open keys is what makes CA25F's selection slow.** For each successful path CA25F compares all requested keys with each other. With that count taken from CA22H's index, as CA23P does, one selection among 256 keys takes 43 ms instead of 315.

**Marking the requested positions beforehand is a small extra,** worth having only once the counts are cheap: then 20 ms instead of 43. On its own it changes nothing that can be measured.

**With both, a request in the order of the tree is as fast as CA23P,** 6.9 against 7.1 ms. So one selection needs no session and no cache to be cheap.

**What is left when the orders cross** is a third cost, which neither replacement touches: each open position looks up its key on the route of each path that is left.

The four selections are proved to be one function, for every request and every number. The definitions and theorems are in the verified core. No axiom, no change to earlier modules.

## 2. The two replacements

| Part of CA25F | Original | Replacement |
| --- | --- | --- |
| First counts, one for each successful path | `need`: go through the request, and compare each key with all open ones before it and with the route | `left-by`: go through the route once, and drop a power of two for each open requested key that the index has |
| Is this requested position open? | `decided`: look among the earlier decisions and all bits chosen so far | `marks`: one walk along the request with the index, before the selection |

All four selections take the same list of ends from the same search, the same number, and start afresh. The index is made at most once in each, also if both replacements use it. The division of the paths at an open position is CA25F's own `kept` in all four.

## 3. What is proved

| Statement | Needs coverage | Name |
| --- | --- | --- |
| The powers from one walk along a route are those of CA25F's count | No | `left-is` |
| So the lists of successful paths are the same | No | `paths-are` |
| Selection by marks is CA25F's `pick`, for any list of paths with any counts | No | `picked-is` |
| **All four give CA25F's answer, from any list of ends** | No | `ends-same` |
| **All four are `selected`** | No | `chosen-is` |
| All four give the k-th success of CA24L's table, or `nothing` | Yes | `chosen-exact` |

They are equations for every number, so misses are included. Requests may repeat keys, name keys that no path draws, or leave drawn keys out. Any earlier decisions and any fuel are allowed.

## 4. Controls

Each has its result written by hand, once for all four selections.

| Case | Name |
| --- | --- |
| Two sides that draw in opposite orders, all numbers | `in-order` |
| A path that skips a requested key | `skipped` |
| One number past the end, and one far past it | `missed` |
| A key decided before, with its mark | `preset` |
| A key requested twice, with its marks | `repeated` |
| A drawn key that isn't requested | `uncovered` |
| 64 keys, around each change of the result | `wide-ends` |

**Two wrong shortcuts,** each with a passing neighbour and a file that Agda must refuse:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| Drop a power for every key on the route, without asking the index | `not-by-draws`, `EachDraw` | The request covers the tree |
| Mark a position as open if its key wasn't decided before, though it is requested twice | `not-by-undecided`, `OpenTwice` | No key is repeated |

**Tested by hand, not in CI.** Eight faults were put into copies of `Factors`, and Agda refused the proofs each time: a drawn key not closed in the index, no power dropped, a requested key not closed after its first position, a closed position marked open, the first side not subtracted, a chosen bit forgotten, the paths after a failure left out, and the powers for all positions instead of the open keys.

## 5. Compiled

[`agda/ca28h/run.py`](../../agda/ca28h/run.py) compares the program with an account in Python that lists the assignments and follows each one. **18,766 numbers of 3,905 queries agree,** for each of the four. With the last requested key left out, the four agree with each other at 18,586 numbers. The shortcuts are noticed at 1,972 and 3,087 numbers. The second one is never wrong for covered requests.

**What one selection does,** by GHC's own counting. "Crossed" means that the tree draws the last requested keys first, and "matched" that it draws the first ones in order. A scan is one step of comparing two keys. An index node is one step of finding or closing a key in the index.

| Request | Replaced | Scans | Index nodes | Paths looked at |
| --- | --- | --- | --- | --- |
| 256 keys, 12 successful paths, crossed | Neither | 40,994,312 | 0 | 6,100 |
| | First counts | 5,898,032 | 54,001 | 6,100 |
| | Marks | 38,198,152 | 98,177 | 6,100 |
| | Both | 3,101,872 | 119,537 | 6,100 |
| The same, matched | Neither | 36,355,376 | 0 | 550 |
| | Both | 5,176 | 98,369 | 550 |
| 64 keys, 768 successful paths, crossed | Neither | 70,036,144 | 0 | 86,524 |
| | First counts | 24,628,144 | 866,785 | 86,524 |
| | Both | 24,584,464 | 870,881 | 86,524 |
| The same, matched | Neither | 33,650,206 | 0 | 3,178 |
| | Both | 18,046 | 82,913 | 3,178 |

**The two savings in scans add up exactly.** For 256 crossed keys the counts save 35.1 million, with or without marks, and the marks save 2.8 million, with or without the counts. The 3.1 million scans that remain are the third cost. The marks' saving doesn't grow with the number of paths, and that of the counts does.

**Times.** Seven rounds after a warm-up, interleaved, a new process each time. The time is that of the whole process, and starting and stopping alone take 0.82 ms. "Search only" reads the request and finds the ends.

| Request, last success | Search only | Search and index | Neither | First counts | Marks | Both | CA23P |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 16 keys, 12 paths, crossed | 0.86 | 0.87 | 1.06 | 0.94 | 1.15 | 0.99 | |
| 64 keys, 12 paths, crossed | 0.78 | 0.93 | 8.70 | 3.34 | 8.84 | 3.29 | |
| 64 keys, 12 paths, matched | 0.84 | 0.94 | 5.91 | 1.69 | 5.73 | 1.18 | 1.11 |
| 256 keys, 12 paths, crossed | 1.13 | 3.58 | 314.94 | 43.28 | 304.44 | 20.14 | |
| 256 keys, 12 paths, matched | 1.01 | 3.35 | 309.04 | 29.50 | 291.99 | 6.88 | 7.14 |
| 64 keys, 768 paths, crossed | 7.72 | 7.29 | 355.08 | 114.93 | 350.02 | 113.51 | |
| 64 keys, 768 paths, matched | 4.33 | 3.93 | 174.56 | 6.38 | 176.39 | 6.30 | 5.15 |
| 64 keys, each twice, 12 paths, crossed | 1.00 | 1.31 | 12.89 | 4.07 | 13.10 | 3.82 | |
| 256 keys, 12 paths, crossed, one too many | 1.19 | 3.70 | 311.52 | 41.69 | 310.34 | 19.05 | |

These are medians in ms. The ranges are in [`times.txt`](../../agda/ca28h/times.txt), and the largest differences are far outside them. For 16 keys all four are within each other's ranges.

**A miss costs as much as the last success,** because the top count isn't compared with the number first.

**Allocation goes the other way.** For 256 crossed keys it is 4.86 MB with neither, 8.62 with the counts, 12.21 with the marks and 12.30 with both. Making the index takes 5.8 MB of that. Comparing keys allocates almost nothing, and it is slow all the same. For 768 crossed paths the counts take 67 MB instead of 34, since a path closes its keys in a copy of the index.

The largest live data are 3.62 MB with neither and 2.01 MB with both, in one more run with a small heap. No run was stopped or skipped. The counts are in [`recorded.txt`](../../agda/ca28h/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca28h/raw.csv).

## 6. Limits

- **Keys are long here.** The k-th key has k digits, all the same. So comparing two keys is dear, and the figures say little about short keys. The numbers of comparisons and lookups don't depend on that.
- **The third cost stays:** at each open position, `kept` looks up the key on each route that is left. For 768 crossed paths that is almost all that remains.
- **The first counts walk each route on its own.** CA23P shares the walk between paths with the same beginning, by doing it during the search. Here the search had to be the same for all four.
- The marks are made for the whole request, also if the selection stops at once because there is no success.
- Two selections share no work. That was the point of this step.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca28h/run.py record'`, then `measure 7 agda/ca28h/raw.csv` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca28h/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 6e98e1c3dd945540de99df884d82dddcf21c889b` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** counts, times and memory. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **For a single selection use `chosen indexed indexed`.** It never does more than CA25F in time beyond noise, and it needs no session.
2. **It can stand in for CA23P where only the k-th success is wanted** and the orders agree. CA23P still has the way back from a row to its number.
3. **If crossed requests with many paths matter,** the next thing to replace is the lookup on routes, not the counting.
4. **Compare the number with the total first,** if misses are frequent. That is one addition over the paths.
5. **Change nothing shared.** Whether CA25F should take over the counts by index is a separate proposal.

No decision of Tim's is needed for this step to land.
