# Report: step CA25R (does more fuel keep a page's assignments?)

26 December 2026 · Claude for Timothy Barbour · Brief: CA25R in `doc/TASK-AGDA-CA25.md` · Trace [`doc/trace/CA25R.md`](../trace/CA25R.md) · Base `07f5295bf9a388aab893ed05b3d0177a52931ee6`, a `main` that has CA24Q (#899) and CA23H · Sources [`agda/clients/CA25R/`](../../agda/clients/CA25R), [`agda/test/refused/CA25R/`](../../agda/test/refused/CA25R), [`agda/ca25r/`](../../agda/ca25r)

## 1. Answer

**There is an exact test.** Take a page of the path order, by offset and length, and more fuel. The page holds the same assignments as before if and only if none of its rows gets a position outside the page (`leaves-kept`, `kept-leaves`). CA24Q's test of the two bounds was sufficient only.

**`Decide.leaves` answers `nothing`, or names the first row that leaves,** with its position before and after. Pages that cross the end of the table count the rows that exist. The request must cover the tree. No other condition is needed.

**The order is a separate question, with its own exact test** (`Decide.in-order`). All four pairs of answers occur. If both answers are yes, no row of the page has moved, and the other way round (`neither-moves`, `unmoved-both`).

**The new positions are now cheap to find.** `Rank.gone` gives CA24Q's page with the open keys counted once, by CA23H's powers of two. Compiled, the last row of a request with 256 keys takes 110 ms instead of 4,399 ms, and 64 rows with 64 keys 57 ms instead of 1,303 ms.

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. Why the page's own rows are enough

**The page has n places, and its n rows go to n different positions.** If all of these lie on the page, they use up its places, so no other row can come in. That is the only idea in the proof of sufficiency (`all-taken`, `filled`). It needs no least or largest position, so an empty page is no special case.

**The review's test is this one:** n distinct positions, all within the same interval. That they are distinct doesn't have to be checked, since the new position decides the old one.

**A page with clean bounds needs no rows.** `leaves` asks CA24Q's test first. For the whole table of 256 keys it answers without looking at any row.

**The powers.** An open key of a row and a paid draw each take the first size from the list. The landed ranking counts the open keys again each time. `rank` walks each key of the request once per row.

## 3. What is proved

| Statement | Name |
| --- | --- |
| Ranking with the powers gives CA21G's `index` and `rank-of` | `row-number-exact`, `rank-exact` |
| The moved page equals CA24Q's `refined`: positions, rows, routes, ends, order | `gone-exact` |
| **`leaves` is `nothing` if and only if each number is on the page after the change exactly when it was before** | `leaves-kept`, `kept-leaves` |
| A named row was on the page, and its new position is outside | `leaves-named` |
| The same in terms of assignments: every one is still there, and none is new | `still-shown`, `none-new` |
| If every assignment of the page is still there, the answer is `nothing` | `shown-leaves` |
| `in-order` is true if and only if the new positions rise with the old ones | `order-kept`, `kept-order` |
| Kept and in order, if and only if no row of the page moves | `neither-moves`, `unmoved-both` |
| `judge` gives both answers in one pass | `judge-exact` |

All need coverage, except `row-number-exact`. `Window` holds the part that is about numbers alone.

## 4. Controls

Two keys, and the tree draws the second one: positions 0, 1, 2, 3 go to 0, 2, 1, 3.

| Case | New positions | Same assignments | In order | Name |
| --- | --- | --- | --- | --- |
| Scattered: rows 0 and 1 | 0, 2 | No, row 1 leaves | Yes | `scattered` |
| Lucky: rows 1 and 2, both bounds inside a halted end | 2, 1 | Yes | No | `lucky` |
| Clean: the whole table | 0, 2, 1, 3 | Yes | No | `clean-page` |
| One row: row 0, and row 1 | 0, and 2 | Yes, and no | Yes | `single` |
| No rows: length zero, and past the end | none | Yes | Yes | `empty` |
| Clipped: two rows from 2 on, with length 5 | 1, 3 | No | Yes | `clipped` |
| No new units, bounds not clean | 1, 2 | Yes | Yes | `no-units` |
| Three keys, the last drawn first: rows 0 to 2 | 0, 4, 1 | No | No | `scattered-mixed` |

There are also pages over two halted ends (`two-ends`), repeated and preset keys (`repeated`, `preset`), and 64 keys (`wide-pages`). Without coverage the pass finds no rows in the example, where CA24Q finds four (`uncovered`).

**Two wrong tests,** each with a passing neighbour:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| Look only at where the first and the last row go | `not-ends`: 0, 4, 1 | Pages of two rows, and the whole table |
| Ask whether the rows are in one piece anywhere | `not-one-piece`: one row that moved | The scattered and the lucky page |

The two refused files take one question for the other: `OrderIsNotKept` and `KeptIsNotOrder`. Each holds an accepted twin.

**Tested by hand, not in CI.** Nine faults were put into copies of `Rank` and `Decide`, and Agda refused the proofs each time: a true bit's size not added, a size taken by a decided key, a size kept at a paid draw, the wrong side ranked, the old fuel used, the offset not reduced, the test stopped after the first row, a row named by a wrong number, and each row compared with the bound only and not with the row before it.

## 5. Compiled

[`agda/ca25r/run.py`](../../agda/ca25r/run.py) compares the program with an account in Python that follows each assignment on its own with both amounts of fuel, and compares sets of assignments. **42,561 pages of 5,691 queries agree,** both answers and the moved rows. In 5,735 pages the assignments are kept although a bound isn't clean. 1,766 pages with more than one row aren't kept, 944 of them in order. Looking at the first and last row only is wrong in 263 pages, and asking for one piece anywhere in 1,031.

**What one request enters,** by GHC's own counting. All rows here belong to halted ends:

| Request | Way | Draws of the tree | Keys passed for numbers | Keys passed in counting |
| --- | --- | --- | --- | --- |
| 64 keys, 64 rows moved | `gone` | 265 | 4,096 | 64 |
| | CA24Q | 265 | 4,096 | 129,874 |
| 256 keys, 1 row moved | `gone` | 25 | 256 | 256 |
| | CA24Q | 25 | 256 | 38,920 |
| 64 keys, 64 rows, kept and cut: both answers | `judge` | 97 | 4,096 | 64 |
| | CA24Q's positions | 97 | 4,096 | 64,608 |
| 256 keys, the whole table: only whether kept | `leaves` | 0 | 0 | 256 |

**The tree visits are the same.** All of the saving is in the counting of keys: it happens once for the request, instead of once for each open key of each row. No engine enters the solver that lists completions.

**Times.** Seven rounds after a warm-up, interleaved, a new process each time, one request in each. The time is that of the whole process, and starting and stopping alone take 0.99 ms.

| Request | Way | Median ms (least to most) | Allocated MB |
| --- | --- | --- | --- |
| 64 keys, 64 rows moved | `gone` | 57.24 (50.67 to 71.05) | 6.75 |
| | CA24Q | 1,303.16 (1,135.98 to 1,655.07) | 29.75 |
| 256 keys, 1 row moved | `gone` | 110.41 (87.43 to 120.30) | 3.46 |
| | CA24Q | 4,398.68 (4,269.91 to 5,084.93) | 12.09 |
| 256 keys, 64 rows moved | `gone` | 1,766.39 (1,498.14 to 2,014.02) | 27.03 |
| 8 keys, 256 rows moved | `gone` | 9.77 (7.86 to 14.01) | 14.84 |
| | CA24Q | 11.46 (8.86 to 12.15) | 15.33 |
| 64 keys, 64 rows, kept and cut: both answers | `judge` | 31.40 (29.34 to 38.46) | 1.41 |
| | CA24Q's positions | 531.18 (474.64 to 650.87) | 15.27 |
| 256 keys, 64 rows, kept and cut: both answers | `judge` | 1,386.55 (1,309.36 to 1,815.10) | 6.93 |
| 256 keys, the second row leaves: both answers | `judge` | 143.58 (130.64 to 162.34) | 2.91 |
| 256 keys, the whole table: only whether kept | `leaves` | 33.71 (25.89 to 35.96) | 2.53 |

With 8 keys there is no clear gain. The largest live data are 2.20 MB, in one more run with a small heap. No run was stopped or skipped. CA24Q's way isn't timed for 64 rows of 256 keys, since one row already takes more than four seconds. All loads are in [`times.txt`](../../agda/ca25r/times.txt), the counts in [`recorded.txt`](../../agda/ca25r/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca25r/raw.csv).

## 6. Limits

- **The test looks at every row of a page that is kept but cut.** Rows of ends that lie wholly on the page can't leave it, by CA24Q's `whole-end-stays`, and could be passed over. That isn't done.
- **Wide requests are still not linear.** For each key of a row its earlier decisions are searched in a list, which the counts above don't show. 64 rows of 256 keys take 1.8 s.
- **`leaves` asks about the same page.** Rows that move together to another page count as leaving.
- The first bounds test still counts the open keys at each paid draw, as in CA24Q.
- The answer is for one amount of new fuel. A page that is kept now can be scattered by the next unit.
- Without coverage nothing is claimed.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the six modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca25r/run.py record'`, then `measure 7 agda/ca25r/raw.csv` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca25r/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 07f5295bf9a388aab893ed05b3d0177a52931ee6` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** sections 1 to 3 without the costs, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** entries and times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Use `judge`** when a page is shown again with more fuel: it says whether the same assignments are there, and whether they must be sorted anew.
2. **Use `leaves`** when only the first question matters, above all for large pages with clean bounds.
3. **Use `gone` instead of CA24Q's `refined`** for requests with many keys. The result is the same.
4. **Never take one answer for the other.**
5. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
