# Report: step CA28E (a cursor for a block's pages)

27 December 2026 · Claude for Timothy Barbour · Brief: CA28E in `doc/TASK-AGDA-CA28.md` · Trace [`doc/trace/CA28E.md`](../trace/CA28E.md) · Base `6e98e1c3dd945540de99df884d82dddcf21c889b` · Sources [`agda/clients/CA28E/`](../../agda/clients/CA28E), [`agda/test/refused/CA28E/`](../../agda/test/refused/CA28E), [`agda/ca28e/`](../../agda/ca28e)

## 1. Answer

**Yes: a cursor can go from one winner of a block to the next** by adding one to the free digits of the solution that it holds. Pages of any lengths, served one after the other, are together one fresh page of CA26F at the combined length (`pages-joined`).

**A step turns about two digits.** For 64 rows across the middle of a request with 256 keys the cursor turns 306 digits, the one carry over all 192 of them included. CA26F reads 16,448 digits of numbers for the same rows.

**The time of a page doesn't change.** Making and printing the rows, and solving the block, cost far more than finding the numbers. With 256 keys the pages take 69 ms by the cursor and 70 by number.

**The cursor pays where rows are passed and not made.** Passing 64 rows can't be told apart from passing none.

The definitions and theorems are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

**The cursor is the solution that comes next,** or nothing. CA26F solves the block's conditions once, over the positions of the request, with the first requested key as the oldest unknown. Each unknown is free, a constant, or a copy of an older one, perhaps with its sign changed.

**`next` walks from the last requested key towards the first.** A free digit 0 becomes 1, and the walk ends: everything older stays the same value in memory. A 1 becomes 0 and carries. A copy that is passed gets its bit anew, after the older ones are settled. If the carry leaves the first key, there was no further solution.

**Rows are made when they are served** (`serve`), from the solution, and never by `advance`.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **The cursor at `k`, advanced, is the cursor at `k + 1`,** for any store and any `k`, past the end too | `advance-is` |
| A page by the cursor is CA26F's page, and the cursor behind it is the one opened at `k + n` | `serve-is` |
| A page may be cut in two anywhere | `page-cut` |
| Each page of a sequence is CA26F's page from its own number | `pages-are` |
| **All pages of a sequence together are one fresh page** | `pages-joined` |
| The cursor stands at the winner with the number `k`, in the list that tests every assignment | `stands-at` |
| So a sequence serves the winners from `k` on, in the request's order, each once | `pages-winners` |

All are equations for every request, block and earlier decision, repeated keys and impossible blocks included. Coverage isn't needed. CA26F needs it only to say that these winners are those of the search.

**The invariant** is `advance-is`: the cursor always stands before exactly the winners that weren't served. The proof needs one fact about numbers. Adding one flips the last binary digit, and adds one to the rest if that digit was 1.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| A sign change, pages of 1, 0, 2, 5 and 1 rows | Four rows in all, and an empty last page | `in-pages` |
| Two sign changes in a row | One digit moves three keys | `chain-pages` |
| A key requested twice | Both positions follow | `twice-pages` |
| An impossible block | Only empty pages | `impossible` |
| No free digit | One row, then none | `no-digit`, `nothing-asked` |
| A start at the end, and far past it | Only empty pages | `beyond` |
| A carry over all 64 digits, 65 keys | The right row, and the last row has none after it | `all-turn`, `last-one` |

**Two wrong cursors,** each with a passing neighbour and a file that Agda must refuse:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| A copied key keeps its bit | `not-stale`, `StaleCopy` | The key that it copies doesn't move |
| After the last row the digits begin again at 0 | `not-round`, `RoundAgain` | Before the end |

**Tested by hand, not in CI.** Eight faults were put into copies of `Cursor`, and Agda refused the proofs each time: a carry after 0, a carried digit left at 1, a 1 that doesn't carry, a copy not renewed, a cursor that doesn't move within a page or between pages, a cursor that starts again at the end, and no end at all.

## 5. Compiled

[`agda/ca28e/run.py`](../../agda/ca28e/run.py) compares the program with an account in Python that tests every assignment, and knows no store and no digit. **18,000 sequences with 46,029 pages and 23,330 rows agree,** by the cursor and by number. So does the row behind each sequence, where the cursor passes the rows and makes none. 1,663 of the 3,600 queries have no winner, 388 have one. The wrong cursors are noticed in 1,715 and 5,733 sequences.

**What one request does,** by GHC's own counting, for 8 pages of 8 rows across the middle, where one step carries over all digits:

| Request | Way | Equations solved | Digits read from numbers | Digits turned | Copies passed | Copied bits worked out |
| --- | --- | --- | --- | --- | --- | --- |
| 64 keys, free keys last | cursor | 16 | 65 | 162 | 16 | 32 |
| | by number | 16 | 4,160 | 0 | 0 | 1,024 |
| 256 keys, free keys last | cursor | 64 | 257 | 306 | 64 | 128 |
| | by number | 64 | 16,448 | 0 | 0 | 4,096 |
| 256 keys, copies last | cursor | 128 | 257 | 242 | 8,064 | 8,192 |
| | by number | 128 | 16,448 | 0 | 0 | 8,192 |

**The block is solved once** for all pages, as often as for a single row. Rows are made in the same number by both ways: 64, with one step for each key.

**"Copies last" is the bad case.** If every free key comes before all its copies, each step passes all copies and works them out anew, as often as by number. Only the digits are saved then.

**Times.** Seven rounds after a warm-up, interleaved, a new process each time. The time is that of the whole process, and starting and stopping alone take 0.80 ms. "Solve" finds and shows the first row only. "Pass" lets the cursor pass all 64 rows and shows the next one.

| Request, 8 pages of 8 | Solve | Pass | Cursor | By number |
| --- | --- | --- | --- | --- |
| 16 keys, free keys last | 0.77 | 0.76 | 1.26 | 1.27 |
| 64 keys, free keys last | 2.03 | 1.98 | 5.05 | 5.26 |
| 64 keys, copies last | 2.87 | 3.00 | 5.75 | 5.84 |
| 256 keys, free keys last | 43.75 | 44.59 | 69.37 | 69.93 |
| 256 keys, copies last | 94.04 | 90.08 | 132.04 | 131.35 |

These are medians in ms. In no line can the cursor be told from the numbers. For 256 keys and free keys last, all of it allocates 239.4 MB by the cursor and 241.4 by number. Solving takes 69.4 of that. The other 170 are for making and printing 64 rows.

The largest live data are 2.16 MB, in one more run with a small heap. No run was stopped or skipped. The ranges and one-row pages are in [`times.txt`](../../agda/ca28e/times.txt), the counts in [`recorded.txt`](../../agda/ca28e/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca28e/raw.csv).

**A trap for such comparisons.** A control that should solve the block again for each page solved it once: GHC noticed that nothing depends on the page. That control was taken out.

## 6. Limits

- **One block only,** as in CA26F.
- **"About two digits" is counted, not proved.** A single step can turn all digits.
- **A copied bit is looked up along the solution,** so it costs steps in proportion to its distance from the key it copies.
- **Rows are made from the start each time,** though neighbours share all older keys. That is where the time goes now.
- A cursor belongs to one block, one request and one set of earlier decisions. Nothing in its type says which.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca28e/run.py record'`, then `measure 7 agda/ca28e/raw.csv` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca28e/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 6e98e1c3dd945540de99df884d82dddcf21c889b` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** counts, times and memory. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Use the cursor** if a client goes on from page to page, or passes rows without showing them. It needs no numbers.
2. **Keep CA26F's `page`** for a jump to any number. The two fit together: `open-at` starts a cursor anywhere.
3. **Don't expect faster pages.** To gain time, share the older part of neighbouring rows, or solve faster.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
