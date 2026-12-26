# Report: step CA22F (when are the successful rows in order?)

26 December 2026 · Claude for Timothy Barbour · Brief: CA22F in `doc/TASK-AGDA-CA22.md` · Trace [`doc/trace/CA22F.md`](../trace/CA22F.md) · Base `cf83846a` · Sources [`agda/clients/CA22F/`](../../agda/clients/CA22F), [`agda/test/refused/CA22F/`](../../agda/test/refused/CA22F), [`agda/ca22f/`](../../agda/ca22f)

## 1. Answer

**The successful rows, path after path, are in lexicographic order exactly if at every paid split the last successful row on the left is before the first one on the right.** Splits with an empty side pass. `Span.ordered?` tests this without making any list of rows, and `Exact.exact` proves both directions.

**If the request covers the tree, that is exactly if the list is CA20C's table of assignments without its failed and halted rows** (`literal`). The first statement needs no coverage.

**The order of the results is another matter** (section 4). Results can rise while rows don't, and the other way round.

**The first and last rows are cheap.** Each position is one look-up of a decision, and only the positions that a comparison reaches are made. With 256 keys, 16 of them drawn, one test takes about 0.2 ms (section 5).

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

A successful path stands for all rows that agree with its bits. The first of them has `false` at each open key, and the last has `true`. Both can be written down from the decisions alone (`edge`).

`span` goes down the tree and keeps one of three things for each part: no successful row, a first and a last row in order, or "not in order". At a paid split, `join` compares the left part's last row with the right part's first one. An empty part leaves the other as it is, so rows on both sides of an empty branch do meet.

## 3. What is proved

| Statement | Needs coverage | Name |
| --- | --- | --- |
| The two edges are the first and the last of a path's completions | No | `block-edges` |
| Joining two parts describes the two lists put together | No | `joined` |
| The span describes the list of successful rows, at every fuel | No | `span-right` |
| `ordered?` says `true` exactly if that list is rising | No | `exact` |
| The list is the successful subsequence of `by-path` | Yes | `subsequence` |
| Two rising lists with the same members are equal | No | `rise-unique` |
| `ordered?` says `true` exactly if the list is the filtered table | Yes | `literal` |

"Rising" is CA18D's: each row is before all later ones. So a row that is listed twice, which can happen without coverage, counts as out of order.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| A draw that skips an open key | Out of order: 110 comes before 101 | `inversion` |
| The same with one side failing | In order, though the list with the failed rows isn't | `hidden-inversion` |
| An empty branch between two others | Rows on both sides are compared: one tree in order, one not | `empty-middle` |
| An unused key requested before the drawn one | Out of order. After it, or decided before: in order | `unused-key`, `decided-key` |
| Stopped by fuel | In order, because nothing has succeeded yet | `stopped` |
| A constant result | Four times 7, and the rows are out of order | `constant` |
| Results 0, 1, 2, 3 | The rows are out of order | `rising-results` |
| Results 2, 1 | The rows are in order | `falling-results` |

| Wrong account | Refuted by |
| --- | --- |
| Compare only paths that stand side by side | `not-side-by-side`, by an empty branch between them. It is right where every branch succeeds |
| Compare only the first rows | `not-first-rows`, by an unused key in front |
| The results rise exactly if the rows do | `not-results-tell` |

The refused files `AcrossTheGap` and `UnusedKeyFirst` hold the first two trees, each with an accepted twin.

**Tested by hand, not in CI.** Seven faults were put into copies of `Span`, and Agda refused the proofs each time: the part before an empty branch forgotten, the first rows compared, the left part's last row kept, an inversion on the right lost, failed or halted ends counted as successes, and equal rows accepted.

## 5. Compiled

[`agda/ca22f/run.py`](../../agda/ca22f/run.py) compares the program with an account in Python that follows each assignment and sorts them by their paths. **8,480 requests agree,** by the test and by the list. 1,156 are out of order. In 1,923 the successful rows are in order while the list with the failed and halted rows isn't. In 629 the results are in order and the rows aren't, and in 298 it is the other way round. The two wrong tests fail at 190 and 616 requests.

**What one request enters,** by GHC's own counting. The solver is the one that lists completions, and the test never enters it.

| Request | Successful paths | Test: positions made | Compared | List: positions compared | Solver |
| --- | --- | --- | --- | --- | --- |
| 14 keys, the first 2 drawn in a row | 2 | 2 | 1 | 159,744 | 12,327 |
| 14 keys, the first 8 drawn in a row | 8 | 56 | 28 | 212,160 | 16,500 |
| 256 keys, the first 16 drawn in a row | 16 | 240 | 120 | not run | |
| 14 keys, the first 8 drawn in a full tree | 256 | 3,586 | 1,793 | 212,993 | 23,040 |
| 14 keys, the last 8 drawn in a full tree | 256 | 2 | 1 | 322 | 627 |

**The cost of the first and last rows** is two positions for each position compared. A comparison stops at the first difference, and the rest of both rows is never made. The unused keys of a wide request cost nothing if they come after the drawn ones.

**Times.** Seven rounds after a warm-up, interleaved, a new process each time, on an otherwise idle container with four processors. The time is that of the whole process, and starting and stopping alone take 0.78 ms.

| Request | Way | Requests in the process | Median ms (least to most) | Allocated MB |
| --- | --- | --- | --- | --- |
| 14 keys, the first 8 drawn in a row | Test | 20 | 1.34 (1.16 to 1.82) | 0.96 |
| 14 keys, the first 8 drawn in a row | List | 1 | 27.82 (26.97 to 29.10) | 145 |
| 256 keys, the first 16 drawn in a row | Test | 20 | 4.23 (4.13 to 4.63) | 6.24 |
| 14 keys, the first 8 drawn in a full tree | Test | 20 | 17.75 (17.44 to 23.63) | 26.1 |
| 14 keys, the first 8 drawn in a full tree | List | 1 | 32.93 (32.83 to 33.56) | 159 |
| 14 keys, the last 8 drawn in a full tree | Test | 20 | 4.59 (4.34 to 5.90) | 12.6 |
| 14 keys, the last 8 drawn in a full tree | List | 1 | 1.40 (1.30 to 1.69) | 1.32 |

- **The test follows the number of paths, the list the number of rows.** An early inversion ends both soon, and then the list is cheap too.
- The most live data in any run was 0.18 MB.

All loads are in [`times.txt`](../../agda/ca22f/times.txt), and the raw samples in [`raw.csv`](../../agda/ca22f/raw.csv).

## 6. Limits

- The test visits every path of the bounded search. It isn't a condition that can be read off the plan's text.
- The answer belongs to one fuel. More fuel can bring successful rows that are out of order.
- It says that the rows are out of order, not where.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca22f/run.py record'`, then `measure 7 agda/ca22f/raw.csv` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca22f/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base cf83846ae29528ce7e2e739ab03a8aba67974fe8` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs the eight parts on the PR |

**Proved:** sections 1 to 3 without the costs, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** entries and times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Use `ordered?` before promising an order of successful rows,** for example to merge or page them.
2. **To get the order by construction,** request the keys in the order in which they are drawn. CA20C's `Ordered` says when that is enough for all rows.
3. **Never infer the order of rows from the order of results.**
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
