# Report: step CA27G (one index for many selections in the order of the request)

27 December 2026 · Claude for Timothy Barbour · Brief: CA27G in `doc/TASK-AGDA-CA27.md` (PR 1016) · Trace [`doc/trace/CA27G.md`](../trace/CA27G.md) · Base `d4b040b4e08da41f331411834f5893cb8300a5ec` · Sources [`agda/clients/CA27G/`](../../agda/clients/CA27G), [`agda/test/refused/CA27G/`](../../agda/test/refused/CA27G), [`agda/ca27g/`](../../agda/ca27g)

## 1. Answer

**An index can remember what earlier numbers have read, and every answer is still the one that CA25F gives from the start.** This holds after any history: numbers in any order, repeated, or past the end (`as-fresh`, `all-as-fresh`). Coverage isn't needed for it. With coverage each answer is the k-th row of CA24L's table that won (`from-table`).

**A key that no path drew needs one place, not two.** Both of its bits leave the same paths, so they share what is below. A request of 64 keys on one path has 64 places, however many numbers are asked and however far apart they are (`one-line`).

**The same number again costs no path at all,** and leaves the index as it is (`ask-again`).

**Compiled, 32 numbers far apart of a request with 256 keys take 25 ms,** against 1,071 ms if each selection starts again on the same list of paths. One number alone takes 21 against 101 ms.

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

`opened` runs the search once and keeps the successful paths. The open keys are counted by CA23P's index, once for the request. The positions where an open key stands first are marked at the same time, since they don't depend on any bit.

`ask` walks down the marked positions. What it finds at a position is one of these:

| Place | Holds | What happens |
| --- | --- | --- |
| Not read | Paths | They are looked at once. The place then keeps a count and gives the paths to the next one |
| Read, no path drew the key | The number of successes with `false`, one index below | Both bits go on there |
| Read, some path drew it | The number of successes with `false`, one index for each bit | The true side is taken from the paths only when a number goes there |

So counts are kept for prefixes that were read, and paths only at the edge of what was read.

**A shared place must not say which bit was taken.** So nothing in the index does. A key that is requested twice gets its second bit from the walk.

**A session holds its own keys and decisions,** so a caller can't read it with those of another request. It belongs to one fuel (section 4).

## 3. What is proved

For every request, tree, fuel and earlier decisions, repeated keys included:

| Statement | Needs coverage | Name |
| --- | --- | --- |
| **After any numbers, any number gets the answer of CA25F's `selected`** | No | `as-fresh` |
| A list of numbers gets the list of those answers | No | `all-as-fresh` |
| It is the k-th row of the table that won, or `nothing` past the end | Yes | `from-table` |
| The same number again: the same answer and the same index | No | `ask-again` |
| If no path drew a key, its two sides are the same list of paths | No | `undrawn` |
| The start holds the paths that CA25F finds | No | `opened-sound` |

The proof says for each place which paths a fresh selection would have there (`Holds`), and that asking keeps this true (`find-right`).

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| CA25F's example, whose two sides draw their keys in opposite orders | 0, 2, 2, 5, 6, 7, then `nothing` | `in-order` |
| Backwards, twice the same, 1,000, then a good number again | The same results at the same numbers | `any-order` |
| Row and route after other numbers | Those of CA25F | `whole` |
| What is held after no number, one, the same three times, two | 0, 3, 3 and 4 places; 5, 9, 9 and 8 paths | `grows` |
| A key requested twice, and not drawn | Bits that agree, one place for both | `repeated`, `shared-place` |
| A key decided before; little fuel; no success; no coverage | As CA25F | `preset`, `stopped`, `none-won`, `uncovered` |
| 64 keys, five numbers up to 2^64 | 64 places on one path, 127 with two drawn keys | `one-line`, `two-lines` |

**Two wrong ways,** each with a passing neighbour:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| One index below both bits of a key that a path drew | `not-always-shared`, `OneSide` | The first key isn't drawn |
| Go on with the index when there is more fuel | `not-stale`, `MoreFuel` | The number stands before every new success, or the fuel is the old one |

The two refused files each hold an accepted twin.

**Tested by hand, not in CI.** Eight faults were put into copies of `Index`, and Agda refused the proofs each time: a shared path that keeps its size, only the first path asked whether it drew the key, the true side taken with `false`, the first side not subtracted, the two sides exchanged after a number, a key left open after its first place, the paths after a failure left out, and the count of all paths taken for one side.

## 5. Compiled

[`agda/ca27g/run.py`](../../agda/ca27g/run.py) compares the program with an account in Python that lists the assignments and follows each one. **20,325 histories of 4,065 queries agree,** 67,727 numbers in all, 31,804 of them past the end. So does what the index holds after each history: places, cells and paths. An index made with one unit of fuel less is wrong in 3,027 of them.

**Paths looked at,** by GHC's own counting, with 16 leaves of which 12 win. "Index" adds up three passes over paths: whether the key is drawn, halving, and taking one side. "Again" starts CA25F's `pick` anew on the same paths:

| Request | History | Index | Again | Places | Paths held |
| --- | --- | ---: | ---: | ---: | ---: |
| 256 keys, last ones drawn | One number | 6,594 | 6,099 | 256 | 19 |
| | 32 times the same | 6,594 | 195,168 | 256 | 19 |
| | 32 neighbours | 6,660 | 195,120 | 264 | 12 |
| | 32 far apart | 6,660 | 195,088 | 264 | 12 |
| 256 keys, first ones drawn | One number | 1,044 | 550 | 256 | 19 |
| | 32 neighbours | 1,044 | 17,600 | 256 | 19 |
| | 32 far apart | 12,207 | 17,576 | 3,039 | 12 |
| 64 keys, 768 winning paths, last ones drawn | One number | 85,620 | 86,523 | 64 | 1,279 |
| | 32 far apart | 85,136 | 2,752,368 | 90 | 1,248 |

**If the first keys are drawn, the index grows with the paths that were visited.** Each has a line of places of its own (3,039 above). The search runs once in all rows.

**Times.** Seven rounds after a warm-up, interleaved, a new process for each request. The time is that of the whole process, and starting and stopping alone take 0.97 ms.

| Request | History | Index ms (least to most) | Again ms (least to most) | Allocated MB, index and again |
| --- | --- | ---: | ---: | ---: |
| 16 keys, last ones drawn | One number | 1.14 (1.08 to 1.23) | 1.16 (0.96 to 1.28) | 0.28, 0.28 |
| | 32 far apart | 1.45 (1.19 to 1.70) | 5.53 (5.03 to 7.26) | 0.73, 2.08 |
| 256 keys, last ones drawn | One number | 21.06 (16.53 to 23.59) | 101.23 (82.00 to 139.94) | 11.05, 7.79 |
| | 32 times the same | 25.97 (22.45 to 27.36) | 1,413.48 (810.25 to 1,578.76) | 17.05, 43.57 |
| | 32 neighbours | 25.26 (15.49 to 26.95) | 977.55 (866.67 to 1,732.64) | 17.06, 43.57 |
| | 32 far apart | 25.33 (22.07 to 31.18) | 1,071.12 (864.20 to 1,649.69) | 16.74, 43.24 |
| 256 keys, first ones drawn | 32 far apart | 11.49 (10.19 to 14.22) | 956.69 (539.44 to 1,595.86) | 15.99, 13.48 |
| 64 keys, 768 winning paths, last ones drawn | One number | 118.42 (66.74 to 133.98) | 202.55 (135.70 to 247.97) | 19.29, 25.41 |
| | 32 far apart | 124.82 (80.72 to 133.53) | 3,623.37 (3,106.15 to 5,624.91) | 20.95, 403.74 |

**The time doesn't follow the paths alone.** With the first keys drawn the index looks at 12,207 paths against 17,576, and is 80 times faster. `pick` also asks at each position whether the key has a bit already, among all bits taken so far. The index knows that from the marks. This explanation is read off the program, and I didn't time that part alone.

CA25F's own `selected` was also run (letter `s` in the files). One number takes 361.93 ms at 256 keys, because it counts the open keys anew for each path. **Its rows with 32 numbers aren't 32 searches:** the counts show that GHC shares the search between the calls.

The largest live data are 2.08 MB with the index, in one more run with a small heap. No run was stopped or skipped. Some ranges are wide, up to a factor of two, so small differences in these tables mean nothing. All loads are in [`times.txt`](../../agda/ca27g/times.txt), the counts in [`recorded.txt`](../../agda/ca27g/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca27g/raw.csv).

## 6. Limits

- **The size of the index isn't bounded by a theorem.** Read off the program: at each open position there are at most as many places as bit patterns of the drawn keys before it. The Python account confirms the exact sizes for the small cases only.
- Nothing is ever dropped from the index. A caller who wants less must open a new one.
- A number past the end reads the places of the true side, and they stay.
- The whole search runs first, and all successful paths are held at the start.
- An index belongs to one fuel, and it can't be told from its type. With more fuel, open a new one.
- `ask-again` is about equal values. That compiled code doesn't look at paths again is counted, not proved.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca27g/run.py record'`, then `measure 7 agda/ca27g/raw.csv` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca27g/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base d4b040b4e08da41f331411834f5893cb8300a5ec` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** sections 1 and 3 without the costs, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** entries and times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Use a session for every request-order selection on wide requests,** also for a single number. It wasn't slower than starting again in any load that was tried. If the two orders agree (CA21F) and one number is enough, CA23P is still the better choice: REPORT-CA25F has 6 ms for it at 256 keys.
2. **For a selector without memory, take over two parts:** CA23P's count at the start, and the marks. They don't need the index.
3. **Change nothing shared now.** Selection over several blocks (CA27P) can use the same shape.

No decision of Tim's is needed for this step to land.
