# Report: step CA24Q (a page carried over to more fuel)

26 December 2026 · Claude for Timothy Barbour · Brief: CA24Q in `doc/TASK-AGDA-CA24.md` · Trace [`doc/trace/CA24Q.md`](../trace/CA24Q.md) · Base `1a3e0bd6cbe0023c9643edd2017d1b1e7b539e9e`, the merge of CA23E, CA23H and CA22F · Sources [`agda/clients/CA24Q/`](../../agda/clients/CA24Q), [`agda/test/refused/CA24Q/`](../../agda/test/refused/CA24Q), [`agda/ca24q/`](../../agda/ca24q)

## 1. Answer

**A page can be carried over to more fuel in one pass, and it keeps its assignments.** `Refine.refined` goes down the tree once for all rows of an old end. For each row it gives the new position, route and end, in the page's old order. The result is the list that CA23E's `carry` and CA21G's selection give row by row (`batched`).

**The page stays in one piece if neither of its two bounds lies inside a halted end** (`keeps-interval`). The rows then have the same numbers as before, perhaps in another order: the same offset and length, read again with more fuel, hold the same assignments and no others.

**Otherwise it can be scattered.** Two keys, and a tree that draws the second one, are enough: rows 0 and 1 go to 0 and 2 (`scattered`). Only rows of the halted ends that a bound cuts can leave the page, so at most two ends are concerned.

**One pass per end pays for finished rows.** For 64 rows of one finished end and 64 keys it takes 37 ms, against 840 ms with a pass for each row and 3,695 ms with the landed functions. **For halted rows it hardly pays,** because each is ranked on its own below the halt (section 5).

The operations, theorems and controls are in the verified core. The theorems need the request to name each key that is drawn while open. No axiom, no change to earlier modules.

## 2. How it works

**The rows of an old end stand together,** and CA23E shows that more fuel moves them only among themselves. So the pass splits the page at each paid draw, by the size of the false side, and goes into a side only if the page has rows there.

- **At a result or a failure** the numbers stay. The rows come from CA23H's `rows`, one after the other.
- **At a halted draw** each row is ranked below that draw with the new units, by CA23E's `renumber`, and followed by CA20C's `fateC`.

**A bound is clean** if it is the start of an end, the end of the table, or anywhere in a finished end. `clean` finds that out down one path. No row crosses a clean bound in either direction (`bound-kept`).

## 3. What is proved

| Statement | Name |
| --- | --- |
| The pass gives `take len` of `drop off` of all rows, each carried over on its own | `moved-exact` |
| So it is the same list as row by row, for every offset and length | `batched` |
| Each row keeps its assignment, and the page's rows are those of CA23H's page, in the same order | `same-row`, `same-rows` |
| A row of a finished end keeps its number, route and end. No coverage needed | `finished-unchanged` |
| No row crosses a clean bound | `bound-kept` |
| **If both bounds are clean, a number is on the page before exactly if its new number is** | `interval-kept` |
| Read again at the larger fuel, the page then has each old assignment, and only those | `still-there`, `nothing-new` |
| On any page, a row whose whole old end is on the page stays on it | `whole-end-stays` |
| CA23E's shift of the numbers among the winners is the same at all rows of one old end | `one-shift` |

**The condition is sufficient, not necessary.** A cut end can keep its rows on the page by luck (`lucky`). To know that before spending the fuel isn't possible: it depends on the draws below the halt.

## 4. Controls

`second` draws the second of two keys, and `three` is the review's tree on three bits.

| Case | Result | Name |
| --- | --- | --- |
| **`second`, rows 0 and 1, 0 units and then 1** | They go to 0 and 2 | `scattered` |
| All four rows | 0, 2, 1, 3, in one piece | `whole-stays` |
| Rows 1 and 2 | 2 and 1. The bounds aren't clean, and the page stays in one piece | `lucky` |
| `three`, rows 4 to 7 | 4, 6, 5, 7. Clean bounds | `three-pages` |
| `three`, rows 2 to 5 | 2, 3, 4, 6. Row 5 leaves | `three-pages` |
| A finished end cut in the middle | Its rows are unchanged | `finished-cut` |
| Failure, success and halt on one page | Three kinds of ends | `three-ends` |
| **Late winners before the page** | The page stays, and its winners go from numbers 0 and 1 to 2 and 3 | `late-winners` |
| A repeated key, and `x` decided before | As expected | `repeated`, `preset` |
| Past the end, across it, no rows | Nothing, the last row, nothing | `edges` |
| The request leaves a drawn key out | The two ways differ, so coverage is needed | `uncovered` |
| 64 keys, two rows at the middle | They go far apart, computed inside Agda | `wide-page` |

**Two wrong ways,** both refuted by rows 0 and 1 of `second`:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| Read the same numbers again and take the rows found for the old ones | `not-reread`, `SameNumbers` | The first row; a tree in the request's order |
| Carry the first row, and count on from there | `not-count-on` | One row; a finished end |

The refused file `CutEnd` asks for a clean bound where there is none. Both refused files hold an accepted twin.

**Tested by hand, not in CI.** Eight faults were put into copies of `Refine`, and Agda refused the proofs each time: the first side not subtracted, too many rows on the second side, its size not added, no new units below the halt, the old fuel for the row's new place, a clean bound at the end of a block denied, every bound of a halted end allowed, and only the first bound checked.

## 5. Compiled

[`agda/ca24q/run.py`](../../agda/ca24q/run.py) compares the program with an account in Python that follows every assignment at both fuels and sorts. **37,550 pages of 5,691 queries agree,** 77,854 rows in all, with the clean bounds and the numbers among the winners.

- 30,831 pages have clean bounds, and none of them is scattered. In 1,352 the rows change places.
- Of the 6,719 other pages, 2,162 lose rows, and 4,557 stay in one piece by luck.
- Reading the same numbers again is wrong in 3,900 pages, and counting on in 3,408.

**Three ways,** which print the same rows: one pass for the page, one pass of `refined` for each row, and the landed functions row by row. The second separates what batching gains from what the faster way to make a row gains. Entries by GHC's own counting, and the median time of seven interleaved rounds after a warm-up, with the range, for a whole process and one request. To start and stop alone takes 0.84 ms.

| Request | Way | Draws passed | Draws below a halt | ms: median (least to most) | Allocated MB |
| --- | --- | --- | --- | --- | --- |
| 64 keys, 64 rows of a finished end | One pass | 16 | 0 | 36.73 (34.59 to 46.28) | 6.38 |
| | A pass for each row | 1,024 | 0 | 839.88 (819.88 to 1,157.90) | 33.07 |
| | Row by row | 2,048 | 0 | 3,694.66 (3,484.67 to 4,208.99) | 94.20 |
| 64 keys, 64 rows of a halted end | One pass | 9 | 256 | 1,200.89 (1,094.82 to 1,496.46) | 29.75 |
| | A pass for each row | 576 | 256 | 1,639.13 (1,467.12 to 1,934.55) | 44.56 |
| | Row by row | 1,216 | 128 | 6,424.83 (5,822.61 to 7,787.88) | 148.37 |
| 8 keys, 256 rows, each a finished end | One pass | 255 | 0 | 6.81 (5.97 to 7.88) | 14.59 |
| | A pass for each row | 2,048 | 0 | 16.32 (14.28 to 17.49) | 19.07 |
| | Row by row | 4,096 | 0 | 18.87 (15.01 to 21.45) | 20.60 |
| 256 keys, 64 rows of a finished end | One pass | 16 | 0 | 1,099.43 (1,001.45 to 1,279.35) | 22.36 |
| | A pass for each row | 1,024 | 0 | 45,217.42 (40,067.32 to 53,195.80) | 156.23 |

`Draws passed` is the sum of `movedC`, `carryC` and `place-atC`, and `Draws below a halt` that of `rank-ofC` and `fateC`. Row by row, the way down below the halt to the new place counts among the draws passed. The solver that lists completions is never entered.

- **Eight halted rows gain nothing from batching:** 248 ms (195 to 261) in one pass, 234 (225 to 247) with a pass for each.
- **A halted row is dear with many keys.** One of 256 keys takes 4.4 s. CA21G's `index` works out the size of the open rest again at each requested key, and each size looks up all keys in the decisions.
- The largest live data are 1.65 MB, in one more run with a small heap. No run was stopped or skipped. The landed functions weren't run on 256 keys, where a request takes minutes.

All loads are in [`times.txt`](../../agda/ca24q/times.txt), the counts in [`recorded.txt`](../../agda/ca24q/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca24q/raw.csv).

## 6. Limits

- **`keeps-interval` is about positions in the whole table.** A page of the successes alone can move although its rows don't (`late-winners`). `one-shift` gives the shift for rows that had won. A page of successes isn't carried over here.
- The result is in the old order. For a page with clean bounds a caller who wants the new order reads the same page at the larger fuel.
- The saved page isn't used: the pass makes its rows again from the offset and length.
- Halted rows aren't batched below the halt. Rows with the same new path could share it.
- Without coverage the pass and the way row by row differ, and neither checks coverage.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca24q/run.py record'`, then `measure 7 agda/ca24q/raw.csv` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca24q/roots.txt)` | Compatible core |
| The same with the stricter audit of the open PR 871, on a copy | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 1a3e0bd6cbe0023c9643edd2017d1b1e7b539e9e` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** sections 1 to 3 without the costs, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** entries and times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Ask `keeps-interval` before a page is shown again with more fuel.** If it says yes, the same offset and length are still the same assignments.
2. **If it says no, carry the rows over with `refined`,** or widen the page to the whole ends that its bounds cut.
3. **Before halted rows of wide requests are carried over in practice, give the ranking CA23H's list of sizes.** That is a separate step.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
