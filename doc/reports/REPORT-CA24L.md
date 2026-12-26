# Report: step CA24L (a slice in the order of the request)

26 December 2026 · Claude for Timothy Barbour · Brief: CA24L in `doc/TASK-AGDA-CA24.md` · Trace [`doc/trace/CA24L.md`](../trace/CA24L.md) · Base `01be3ec847ba15075c2f918e327ed5881e20bc81` · Sources [`agda/clients/CA24L/`](../../agda/clients/CA24L), [`agda/test/refused/CA24L/`](../../agda/test/refused/CA24L), [`agda/ca24l/`](../../agda/ca24l)

## 1. Answer

**A caller can always have the rows in the order of its request, also where the tree draws the keys in another order.** `Slice.slice` gives any number of rows from any offset. Each row has the route and the end of its own path.

**The slice is exactly that part of the table of all assignments** (`slice-table`), for every tree, request, fuel, list of decisions, offset and length. The table is CA21F's list `assignments`, with each row followed through the tree.

**If the request covers the tree, the table is a permutation of all completions in path order,** with routes and ends (`permuted`, `full-permuted`). The two are the same list exactly if CA21F's condition on the paid splits holds (`same-list`, `only-if-paid`).

**Compiled, 8 rows at the end of a table of 65,536 take about 1 ms, the start of the process included.** To list all paths and sort them takes 936 ms. **The lazy table without sorting takes 5 ms,** so at this size most of the gain comes from not sorting (section 5).

The operation, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

**The rows don't depend on the tree.** They are the consistent rows of the request, the first key slowest. An open key divides them into two halves of known size. If the offset lies in the second half, the first one is stepped over in one comparison. The sizes are CA22G's list of powers of two, one dropped at each open key.

**The end of a row does depend on the tree, and only on one path.** CA20C's `fate` follows the row's assignment. So the order in which the tree draws its keys doesn't matter.

**Rows are made on demand.** `slice` takes the first `n` rows of a lazy list that starts at the offset.

## 3. What is proved

| Statement | Needs coverage | Name |
| --- | --- | --- |
| The rows from an offset on are the table's rows without the ones before | No | `rows-drop` |
| A slice is `take n` of `drop k` of the table | No | `slice-table` |
| Two slices, one after the other, are one slice | No | `slices-join` |
| Full demand gives the whole table, and past its end there is nothing | No | `slice-all`, `slice-past` |
| Each row shown is consistent, and its end is its own | No | `shown` |
| The table is a permutation of CA21G's list of all completions: a one-to-one correspondence of the positions | Yes | `permuted`, `full-permuted` |
| Each row shown has a rank among the paths, and CA21G's selection there gives the same row, route and end | Yes | `crossed` |
| The table is that list exactly if each paid split takes the first open key | Yes | `same-list`, `only-if-paid` |

## 4. Controls

`opposed` draws `x`, then `y` and `z` after false, and `z` and `y` after true. None of the six requests has the order of its paths (`never-literal`).

| Case | Result | Name |
| --- | --- | --- |
| `opposed`, all rows | Results 0 to 7 rise. In path order 6 comes before 5 | `in-order` |
| Three rows from the sixth on | Their routes have `z` before `y` | `late-page` |
| Past the end, across the end, no rows | Nothing, the last row, nothing | `edges` |
| All paths, sorted | The same table | `by-sorting` |
| A key requested twice, and one drawn twice | Two bits that agree | `repeated` |
| `x` decided before | Four rows, and no `x` in a route | `preset` |
| Stopped by fuel | Rows of one halted path aren't neighbours any more | `stopped`, `three-ends` |
| The request leaves a drawn key out | The table reads that key as false. It has two rows, the paths have four | `uncovered` |
| 64 keys | The last two rows, four rows across the middle, and past the end, inside Agda | `wide-ends` |

**Two wrong slices,** both refuted by two keys and a tree that draws the second one:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| The rows of the request, with the ends of the paths at the same positions | `not-by-position`, `EndByPosition` | The orders agree, or at the first row |
| A page of the paths, sorted afterwards | `not-sorted-page`, `SortedPage` | Everything is on one page |

The two refused files each hold an accepted twin.

**Tested by hand, not in CI.** Eight faults were put into copies of `Slice`, and Agda refused the proofs each time: the first half not subtracted, the size of the whole block in place of the half, the second half left out, a wrong decision in the first half, one unit of fuel too much, one row too many, a decided key read as true, and a row past the end.

## 5. Compiled

[`agda/ca24l/run.py`](../../agda/ca24l/run.py) compares the program with an account in Python that lists the assignments and follows each one. **48,349 slices of 8,480 queries agree,** 102,809 rows in all: by `slice`, from the whole table, by sorting all paths, and with CA21G's rank and selection for each row. In 3,079 of the queries the two orders differ. The ends by position are wrong in 8,717 slices, and the sorted page in 4,937.

**What one request enters,** by GHC's own counting, for a tree whose two sides draw two keys in opposite orders. Eight rows, at the end of the table:

| Keys | Way | Comparisons | Rows followed | Steps of the sort | Solver |
| --- | --- | --- | --- | --- | --- |
| 12 | `slice` | 12 | 8 | 0 | 0 |
| | Whole table | 0 | 8 | 0 | 4,112 |
| | All paths, sorted | 0 | 0 | 8,191 | 7,294 |
| 256 | `slice` | 256 | 8 | 0 | 0 |

There is one comparison for each open requested key, wherever the offset is. `Solver` is every function that lists completions (CA15A's `Solve`, CA13H's `Enumerate`). It is never entered by `slice`, so there is no hidden table.

**Times.** Seven rounds after a warm-up, interleaved, a new process each time, one request in each, eight rows. The time is that of the whole process, and starting and stopping alone take 0.63 ms.

| Keys, offset | `slice`: median ms (least to most) | Whole table | All paths, sorted | Allocated MB |
| --- | --- | --- | --- | --- |
| 10, last | 0.78 (0.61 to 1.06) | 0.86 (0.79 to 1.04) | 4.90 (4.71 to 6.21) | 0.21, 0.68, 6.41 |
| 14, last | 0.81 (0.72 to 0.97) | 3.26 (2.51 to 3.52) | 159.67 (152.67 to 163.86) | 0.23, 7.37, 169 |
| 16, first | 0.90 (0.78 to 1.08) | 1.03 (0.78 to 1.11) | 143.54 (135.78 to 208.30) | 0.25, 0.33, 230 |
| 16, last | 0.96 (0.78 to 1.16) | 5.15 (4.42 to 6.69) | 936.19 (914.21 to 951.12) | 0.25, 28.6, 848 |
| 64, last | 2.19 (1.91 to 3.00) | not run | not run | 0.63 |
| 256, last | 55.97 (54.92 to 79.78) | not run | not run | 3.89 |

- **At the start of the table the lazy table is as good.** It makes only the rows that are asked for.
- **Late in the table it steps over every row before the offset,** but it follows only the ones that are shown.
- **Sorting needs all paths, even for the first row.** It holds up to 63 MB of live data at 16 keys, against 0.1 MB.
- For 256 keys most of the time goes into finding the open keys, which compares keys pairwise (section 6). The keys are up to 255 digits long.

All loads are in [`times.txt`](../../agda/ca24l/times.txt), and the raw samples in [`raw.csv`](../../agda/ca24l/raw.csv).

## 6. Limits

- **The offset counts rows with failed and halted ends, too.** A slice of the successes in this order isn't offered: their number in each half depends on the tree.
- An offset belongs to one request and one list of decisions. With more fuel the row at an offset stays the same, but its end can change.
- Without coverage a key that the request leaves out is read as false, silently. The operation doesn't check coverage.
- Each key of the request is looked up in the decisions made so far, so a slice is quadratic in the width. CA22H's index would help, and isn't used here.
- Two slices share no work.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca24l/run.py record'`, then `measure 7 agda/ca24l/raw.csv` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca24l/roots.txt)` | Compatible core |
| The same with the stricter audit of the open PR 871, on a copy | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 01be3ec847ba15075c2f918e327ed5881e20bc81` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** sections 1 to 3 without the costs, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** entries and times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Offer this slice where CA21F's `literal?` says no,** or always, if a caller wants the order of its request.
2. **Keep CA21G's selection for the order of the paths.** It keeps the rows of one path together, and this order doesn't.
3. **Don't page the paths and sort each page.** The rows on the page are the wrong ones.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
