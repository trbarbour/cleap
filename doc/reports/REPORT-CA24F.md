# Report: step CA24F (go to a page of payments directly)

26 December 2026 · Claude for Timothy Barbour · Brief: CA24F in `doc/TASK-AGDA-CA24.md` (PR 866) · Builds on [CA23M](REPORT-CA23M.md) · Trace [`doc/trace/CA24F.md`](../trace/CA24F.md) · Base `01be3ec847ba15075c2f918e327ed5881e20bc81` · Sources [`agda/clients/CA24F/`](../../agda/clients/CA24F), [`agda/test/refused/CA24F/`](../../agda/test/refused/CA24F), [`agda/ca24f/`](../../agda/ca24f)

## 1. Answer

**A page of the fee's payments can be computed at its place, without the payments before it.** It is the slice of CA23M's list, with the same status, for every offset, page length, target, both bounds and every fuel (`Right.jumped-right`). So it is also the slice of the generated search (`Right.jumped-search`).

**Its work doesn't depend on the offset.** Ten payments cost ten steps, wherever they are. In a list of 1,000,001 payments a page takes 0.003 ms at any offset. The slice of the list takes 0.003 ms at the beginning, 0.4 ms from 10,000 on and 28 ms at the end.

**The number of payments has a formula too** (`Right.how-many-right`), and so has the `k`-th payment (`Right.pair-right`).

## 2. How the place is found

Let `(x₀ , y₀)` be the first payment that the fuel pays for, as CA23M finds it. Each further payment has one two less and two ones more. So the one that is `i` places on is

> `(x₀ + 2i , y₀ - i)`, if `i ≤ y₀` and `x₀ + 2i ≤ b`.

- `Jump.jump-from` tests `i ≤ y₀`. Otherwise the page is empty. The test matters: natural subtraction stops at 0, and without it a page behind the end would have payments that don't pay the target (control 1).
- The bound on the ones is CA23M's own test, which `going` does anyway at each step.
- The length is `min(y₀, (b - x₀) / 2) + 1`, or 0 if `x₀ > b` or there is no start.

The start takes some tries of CA23M: at most 3 in all requests here. This step doesn't prove that number.

## 3. What is proved

For all inputs, unless a condition is given.

| Statement | Where |
| --- | --- |
| CA23M's list is what follows its start | `Right.list-from-start` |
| Leaving out the first `i` is the jump, if `i ≤ y₀` | `Right.dropped` |
| Beyond that nothing is left | `Right.dropped-all` |
| **The page and its status are CA23M's, also for an empty page** | `Right.jumped-right` |
| **They are those of the generated search** | `Right.jumped-search` |
| **The formula for the number of payments** | `Right.how-many-right` |
| **The `k`-th payment, or that there is none** | `Right.pair-right` |

## 4. Cases

Target 121, at most 120 ones and 60 twos: 61 payments, price 180. All by `refl` in `Controls`.

| Page | Fuel | Reply |
| --- | ---: | --- |
| from 0, 2 long | 180 | `(0 , 60)`, `(2 , 59)`, exhausted |
| from 60, 5 long: exactly the last | 180 | `(120 , 0)`, exhausted |
| from 61 or from 1,000,000 | 180 | none, exhausted |
| 0 long | 180; 179 | none, exhausted; none, cut |
| from 0, 1 long, little fuel | 100 | `(44 , 38)`, cut |
| target 0, or 10 with too few coins | 6; 5 | none, exhausted; none, cut |
| 7 with 3 ones and 5 twos, from 1 and from 2 | 8 | `(2 , 2)`; none |

| Faulty rule | Refuted by | Passes for |
| --- | --- | --- |
| No test for the end | `no-end-wrong`: one place behind the end it returns `(4 , 0)` | `no-end-inside` |
| One more one for each place | `one-each-wrong` | offset 0 |
| The count without the bound on the ones | `all-twos-wrong`: 4 for 2 | the main example |

## 5. Work and time

**Steps of the list and tries for its start,** counted by GHC, for ten payments of the target 2,000,001 with up to 2,000,000 ones and 1,000,000 twos.

| Offset | At its place, fuel 3,000,000 | Slice | At its place, fuel 1,500,000 | Slice |
| ---: | ---: | ---: | ---: | ---: |
| 0 | **10**, 1 | 10, 1 | **10**, 3 | 10, 3 |
| 1,000 | **10**, 1 | 1,010, 1 | **10**, 3 | 1,010, 3 |
| 100,000 | **10**, 1 | 100,010, 1 | **10**, 3 | 100,010, 3 |
| 1,000,000: the last payment, or behind the end | **1**, 1 | 1,000,001, 1 | **0**, 3 | 499,999, 3 |
| the number of payments | **0**, 1 | 1,000,001, 1 | **0**, 3 | 499,999, 3 |

**Times** in ms with the status, collections included, for the larger fuel. Median of seven rounds, and the range.

| Offset | **At its place** | Slice of the list | Allocated, MB |
| ---: | ---: | ---: | ---: |
| 0 | 0.0031 (0.0028-0.0039) | 0.0028 (0.0026-0.0037) | 0.013; 0.013 |
| 100 | **0.0030** (0.0030-0.0054) | 0.0072 (0.0068-0.0093) | 0.013; 0.031 |
| 1,000 | **0.0029** (0.0028-0.0039) | 0.049 (0.041-0.056) | 0.013; 0.19 |
| 10,000 | **0.0030** (0.0028-0.0040) | 0.41 (0.38-0.45) | 0.013; 1.8 |
| 100,000 | **0.0030** (0.0027-0.0034) | 2.97 (2.92-3.41) | 0.014; 18 |
| 1,000,000 | **0.0029** (0.0022-0.0035) | 28.1 (25.7-44.9) | 0.011; 176 |
| the number of payments | **0.0025** (0.0020-0.0036) | 45.2 (44.3-48.6) | 0.009; 184 |

- **For the first pages both cost the same.** From an offset of about 100 on the jump is faster.
- **Most of the 0.003 ms is reading the request and printing the reply.** So the column doesn't tell the cost of the jump itself.
- **"Doesn't depend on the offset" is about steps.** The jump makes one comparison, one product, one sum and one difference with the offset, and these cost more with longer numbers. The formal statement is the equality of the pages. The numbers of steps are observed in the compiled program.
- **Live data** are 0.05 MB for every page, also for the slice, which drops what it has passed. The length of the whole list holds 8.4 MB, the formula 0.05.

## 6. How it was measured

- **Correctness first.** 43,789 compiled requests agree with a model in Python. It is CA20M's account, which draws number by number. For the two lists with up to 1,000,001 payments every number of twos is tried in turn, with a price that is compared with the search on all smaller cases. The pages go up to one behind the end, and to an offset of 10³⁰.
- **Four faulty pages** are noticed by the same grid, each by 180 or more of 4,192 pages.
- **Counts** come from a program of its own, built with `-O0 -fhpc`, one process for each request ([`recorded.txt`](../../agda/ca24f/recorded.txt)). The status makes no further steps.
- **Times** come from GHC's runtime, with Agda's usual flags and `-rtsopts`: 20 requests, in the opposite order in every second round, each in a fresh process, after a warm-up round. Quick requests are repeated within one process, up to 5,000 times, and the start of the process isn't counted. Every output is compared. The limits were 60 s and 4 GB of heap, and none was reached. One check of another branch was in memory and stopped meanwhile. Nothing else ran.
- **Live data** are the most that a full collection found, one after each 256 kB of allocation, apart from the times ([`memory.txt`](../../agda/ca24f/memory.txt)).
- Intel Xeon at 2.1 GHz with four processors. All samples are in [`raw.csv`](../../agda/ca24f/raw.csv), the full tables in [`table.txt`](../../agda/ca24f/table.txt).

## 7. Recommendation

**Use the jump for pages of this query that don't begin at the front, and the formula for the number of payments.** A client that reads all pages in order gains nothing by it, if it keeps the rest of the list.

It is hand-made for this guard, as CA23M's list is. No decision of Tim's is needed for this step to land.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca24f/run.py check'` compares and counts, in about four minutes. CI doesn't run it.
- The same with `measure 7 <file>` and `memory`; `python3 agda/ca24f/run.py table agda/ca24f/raw.csv` prints the table from the samples.
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca24f/roots.txt)`.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
