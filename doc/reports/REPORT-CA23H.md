# Report: step CA23H (a page of the table by path)

26 December 2026 · Claude for Timothy Barbour · Brief: CA23H in `doc/TASK-AGDA-CA23.md` · Trace [`doc/trace/CA23H.md`](../trace/CA23H.md) · Base `ebae4568` · Sources [`agda/clients/CA23H/`](../../agda/clients/CA23H), [`agda/test/refused/CA23H/`](../../agda/test/refused/CA23H), [`agda/ca23h/`](../../agda/ca23h)

## 1. Answer

**Yes. `Page.page` reads any run of positions of CA20C's path order in one pass over the tree.** It is equal to dropping and taking from the actual list, for every offset and length (`page-places`, `page-rows`), and to CA21G's selection at one position after the other, with row, route and fate (`page-selects`). The request must cover the tree.

**The block sizes need no recounting.** CA21G counts the open requested keys anew at each step. Under coverage each paid split halves the block, and so does each open key of a row (`drawn`, `stepped`). So the keys are counted once at the root, and a list of powers of two goes down with the page.

**That is where most of the time went.** With 256 requested keys one row takes about 60 ms as a page and about 5 s by CA21G's selection. With 14 keys a page of 256 rows takes about a tenth of the time of 256 selections (section 5).

The operation, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

At a paid split, all rows of the false side come first, and `s`, the head of the list of sizes, says how many. There are two cases.

- **The page begins at or after `s`.** The false side is stepped over. The page goes on in the true side, with `s` less in its offset.
- **The page begins before `s`.** The false side gives its part. The true side gives the rest of the length, from its start. If nothing is left, that side is not looked at.

At the end of a path the open keys of the row are treated in the same way.

**Coverage makes the sizes right.** If the tree draws a key that the request leaves out, the list has more rows than the sizes say, and the page is wrong (`needs-coverage`).

## 3. What is proved

For a covered request, and for all trees, fuels, earlier decisions, offsets and lengths:

| Statement | Name |
| --- | --- |
| The page is `take len (drop off ...)` of the list with routes and fates | `page-places` |
| Its rows are the same part of CA20C's `by-path` | `page-rows` |
| It is what repeated selection gives, until a position is refused | `page-selects` |
| Each row stands with its own route and fate | `page-fates` |
| Two pages, one after the other, are the page of both lengths | `pages-join` |
| The page of all positions is the whole list | `page-all` |
| A paid split, or an open key of a row, takes one from CA18D's `need`, whatever the bit | `drawn`, `stepped` |

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| A page across the root's split | The last row on the left and two on the right, on two paths | `across`, `across-list` |
| Length 0, inside the table and outside | Empty | `empty-page` |
| A page across the end, at the end, and far behind it | One row, none, none | `past-the-end` |
| One unit of fuel | The page has rows of two halted paths | `cut-page` |
| A key decided before, and one requested twice | Four rows in all, and the page has the middle two | `preset-page` |
| An unused key, first in the request | Two rows in each path | `unused-page` |
| A drawn key that isn't requested | The page differs from the list | `needs-coverage` |

| Wrong page | Refuted by | Right where |
| --- | --- | --- |
| The same part of the table in the order of the rows | `not-lexicographic`, `LexicographicPage` | The page ends before the sixth row (`lexicographic-neighbour`) |
| After a crossed split the old offset is used again | `not-stale`, `StaleOffset` | The page is on one side of the root, or begins at 0 (`stale-neighbour`) |

The two refused files each hold an accepted twin.

**Tested by hand, not in CI.** Seven faults were put into copies of `Page`, and Agda refused the proofs each time: one key too many counted, the wrong rest after a crossing within a row, the full length after a crossing in the tree, the block not subtracted, sizes that don't double, a wrong bit in the route, and a page at a block's edge read from the wrong side.

## 5. Compiled

[`agda/ca23h/run.py`](../../agda/ca23h/run.py) compares the program with an account in Python that follows each assignment and sorts them by their paths. **33,480 pages agree** in rows, routes and fates, by the page, by repeated selection and by the list. 12,019 of them begin past the end, 9,310 are cut short by it, and 5,574 have rows of several paths. The old offset is noticed at 3,898 pages, and the order of the rows at 6,629.

**What one request enters,** by GHC's own counting. "Full tree" draws the first 8 of 14 keys on every path. "Comb" draws 16 keys in a row, and each path ends as soon as a bit is false.

| Request | Way | Steps in the tree | Steps through rows | Block sizes computed | Open keys counted | Solver |
| --- | --- | --- | --- | --- | --- | --- |
| 14 keys, full tree, 16 rows across the middle | Page | 24 | 55 | 0 | 15 | 0 |
| | Selection | 144 | 224 | 344 | 3,616 | 0 |
| | List | | | | | 11,557 |
| 14 keys, full tree, 256 rows at the end | Page | 13 | 540 | 0 | 15 | 0 |
| | Selection | 2,304 | 3,584 | 6,272 | 69,376 | 0 |
| | List | | | | | 23,040 |
| 256 keys, comb, 1 row across the middle | Page | 3 | 257 | 0 | 257 | 0 |
| | Selection | 2 | 256 | 511 | 65,793 | 0 |

"Open keys counted" are the calls of CA18D's `open-keys`. Each of them compares its key with all earlier ones, so even one count is quadratic in the number of different keys.

**Times.** Seven rounds after a warm-up, interleaved, a new process each time, on an otherwise idle container with four processors. Each way serves the same requests and prints the same pages. The time is that of the whole process. Starting and stopping alone take 1.04 ms.

| Request | Requests in the process | Page: median ms (least to most) | Selection | List | Allocated MB: page, selection, list |
| --- | --- | --- | --- | --- | --- |
| 14 keys, 1 row from the start | 10 | 4.49 (3.34 to 4.77) | 4.89 (3.97 to 5.46) | 4.14 (3.36 to 4.68) | 6.14, 6.30, 6.63 |
| 14 keys, 16 rows across the middle | 10 | 5.27 (3.81 to 5.53) | 23.40 (18.04 to 26.14) | 33.02 (30.47 to 42.47) | 8.07, 13.8, 114 |
| 14 keys, 256 rows from the start | 10 | 19.89 (17.83 to 26.55) | 174.77 (168.27 to 226.88) | 22.81 (17.22 to 25.86) | 71.3, 144, 85.1 |
| 14 keys, 256 rows at the end | 10 | 23.34 (17.72 to 27.98) | 246.67 (224.07 to 349.51) | 83.23 (71.29 to 119.87) | 70.4, 183, 291 |
| 64 keys, 16 rows across the middle | 10 | 18.91 (15.45 to 22.69) | 2,652 (2,411 to 4,264) | not run | 6.37, 114 |
| 256 keys, 1 row across the middle | 1 | 60.03 (51.20 to 73.46) | 4,983 (4,716 to 9,504) | not run | 2.72, 18.4 |
| 256 keys, 16 rows across the middle | 1 | 85.31 (80.54 to 114.57) | not run | not run | 4.40 |

**The sizes alone.** Working them out, as the page does once, takes 28.04 ms for 256 different keys in a process of its own, about half of the time for a page of one row. For 64 keys it is 6.51 ms for ten requests, and for 14 keys it can't be told from the start of the process.

- **From the start, the lazy list is as good as the page.** It makes no more of the table than it prints. Its cost grows with the offset.
- The most live data in any run was 0.93 MB, for 256 keys.
- A first run of the measurement was stopped by its limit of 60 s: ten selections with 256 keys were too slow for the run that measures live data. The table is from a second, complete run with one request for that width.

All loads are in [`times.txt`](../../agda/ca23h/times.txt), and the raw samples in [`raw.csv`](../../agda/ca23h/raw.csv).

## 6. Limits

- An offset belongs to one request, one fuel and one list of decisions. More fuel splits halted blocks and moves the rows inside them.
- The page doesn't check coverage. A caller has to know it, for example from `CA20C.Partition.covers`.
- The sizes are whole numbers with as many digits as there are open keys. The offset is as long.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca23h/run.py record'`, then `check`, and `measure 7 agda/ca23h/raw.csv` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca23h/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base ebae456899639f7dd39a180768dd92b1036548c9` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** sections 1 to 3 without the costs, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** entries and times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Use `page` for a page of the table, also for a single row of a wide request.** It gives what CA21G's selection gives, without the recounting.
2. **Carry the sizes in any later selector as well.** The halving holds at every paid split of a covered tree, not only for pages.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
