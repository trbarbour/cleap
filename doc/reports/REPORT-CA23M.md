# Report: step CA23M (an order-sensitive alternative for the fee query)

26 December 2026 · Claude for Timothy Barbour · Brief: CA23M in `doc/TASK-AGDA-CA23.md` (PR 813) · Builds on [CA20M](REPORT-CA20M.md) and [CA21O](REPORT-CA21O.md) · Trace [`doc/trace/CA23M.md`](../trace/CA23M.md) · Base `ebae456899639f7dd39a180768dd92b1036548c9` · Sources [`agda/clients/CA23M/`](../../agda/clients/CA23M), [`agda/test/refused/CA23M/`](../../agda/test/refused/CA23M), [`agda/ca23m/`](../../agda/ca23m)

## 1. Answer

**The fee query can be answered by arithmetic alone, with the same list as the generated search:** the same payments, each as often, in the same order, and with the same status.

**This holds for every fuel, not only for complete fuel.** So the fallback that the brief allows below the price isn't needed, and there is none. With little fuel the search loses exactly the payments with the most twos, so the direct list only has to start a little lower.

**It costs one step for each payment returned.** All 61 payments of 121 units take 0.006 ms, against 261 ms for CA20M's pruned client, 286 ms for the plain search and 289 ms for the reference. The first of them takes 0.002 ms, against 5.9 ms for the plain search, which was the fastest until now.

**It is hand-made for this guard.** The proof is about this one equation, and nothing here derives such a list for another guard.

## 2. The enumerator

A payment `(x , y)` has `x` ones, at most `b`, and `y` twos, at most `c`, and pays `(y + (y + 1)) + x = t`. The fuel is `m`.

1. `y` decides `x`, and one two less is two ones more. So the payments lie on one line, and the search's order is the one with `y` falling.
2. `most` is the highest `y` that the twos, the target and the fuel allow. It uses the machine's quotient.
3. `from-paid` lowers it until the fuel pays for the payment. In all 59,002 compiled comparisons and in the counts below this took at most two steps. That bound is observed, not proved.
4. `going` then lists every payment downwards, until there are too many ones.

**Why little fuel cuts off only the beginning.** The search pays `c - y` for the twos and `b - x` for the ones, and one unit more for each number that isn't 0. With one two less, `x` grows by two, so the price falls, or stays the same if `x` was 0. It never rises. So the affordable payments are the end of the list.

## 3. What is proved

All statements hold for every `t`, `b`, `c` and `m`, unless a condition is given.

| Statement | Where |
| --- | --- |
| **The list equals the one of CA21O's formula, in order** | `Order.in-order` |
| **The whole outcome is that of the generated query:** list, multiplicity, order and status | `Right.direct-right` |
| It has the certificate of the generated source term | `Right.direct-certified` |
| If `b + c ≤ m`, it is CA21O's enumeration of all pairs within the bounds, filtered | `Right.complete-list` |
| **Membership alone:** what is in the list pays, and with an exhausted status every way to pay is in it | `Right.pays`, `all-paid` |
| **Multiplicity:** no payment has two places | `Right.one-place` |
| CA20M's pruned client returns the same page and status, for every solver budget | `Right.pruned-same` |
| The search without pruning returns the same page and status | `Right.searched-same` |

**Order and membership are separate proofs.** `in-order` follows the two lists side by side and never uses who is a member. `pays` and `all-paid` say nothing of the order. The first control below shows that they can't replace `in-order`.

## 4. Cases

At most four ones and two twos, so the price is six. All by `refl` in `Controls`.

| Target, fuel | Reply |
| --- | --- |
| 0 or 10, fuel 6: below the fee, above every coin | none, exhausted |
| 1, fuel 6; 9, fuel 6 | `(0 , 0)`; `(4 , 2)`; exhausted |
| 5, fuel 6 | `(0 , 2)`, `(2 , 1)`, `(4 , 0)`, exhausted |
| 5, fuel 5 | the same three, cut |
| 5, fuel 4 or 3 | `(4 , 0)`, cut |
| 5, fuel 2 | none, cut |
| 7 with three ones and five twos, fuel 8 | `(0 , 3)`, `(2 , 2)`, exhausted |

| Faulty list | What refutes it |
| --- | --- |
| **The most ones first** | Only the order. `same-members` proves that it has the same members, `ones-first-wrong` that it isn't the search's list. Refused file `OnesFirst` |
| **The equation without the fee,** `y + y + x = t` | Its members: `(0 , 2)` for target 4 pays 5 (`fee-free-wrong`). Refused file `FeeFree` |
| The fuel left out | Right from the price on, wrong below (`no-limit-wrong`). Refused file `FuelIgnored` |

Of 970 small searches, the first fault is wrong for 92, and for none of them by its members. The second is wrong for 459, the third for 402.

## 5. Work and time

**Steps or nodes entered,** counted by GHC. For the arithmetic: steps of the list, and tries for its start.

| `t`, `b`, `c`; fuel | Page | **Arithmetic** | CA20M's pruned client | Plain search, lazy | Reference |
| --- | --- | ---: | ---: | ---: | ---: |
| 121, 120, 60; 180: 61 payments | first | **1, 1** | 11,464 | 364 | 22,261 |
| | all | **61, 1** | 11,464 | 22,261 | 22,261 |
| 121, 120, 60; 100: 39 payments | first | **1, 3** | 8,760 | 4,469 | 13,589 |
| 241; 180: everything | first | **1, 1** | 9 | 6 | 16,653 |
| 242; 180: too high | first | **1, 1** | 1 | 16,651 | 16,651 |
| 0; 180: below the fee | first | **0, 0** | 1 | 16,651 | 16,651 |

**Times** for a page with its status, in ms, collections included. Median of seven rounds, and the range.

| `t`, `b`, `c`; fuel | Page | **Arithmetic** | CA20M's pruned client | Plain search, rule | Reference, own status |
| --- | --- | ---: | ---: | ---: | ---: |
| 121, 120, 60; 180 | none | **0.0017** (0.0016-0.0020) | 0.0019 (0.0017-0.0021) | 0.0018 (0.0015-0.0026) | 280 (248-289) |
| | first | **0.0022** (0.0019-0.0031) | 242 (207-270) | 5.88 (5.38-6.41) | 289 (274-290) |
| | middle | **0.0037** (0.0033-0.0040) | 255 (232-262) | 181 (171-183) | 281 (258-288) |
| | all | **0.0059** (0.0049-0.0062) | 261 (229-263) | 286 (265-287) | 289 (257-326) |
| 121, 120, 60; 100 | first | **0.0024** (0.0017-0.0030) | 202 (186-206) | 31.2 (26.3-33.2) | 91.5 (83.3-100.6) |
| | all | **0.0041** (0.0037-0.0070) | 191 (164-201) | 89.7 (71.7-92.2) | 91.2 (72.6-111.4) |
| 241; 180 | first | **0.0022** (0.0018-0.0023) | 2.68 (2.19-2.93) | 0.027 (0.022-0.034) | 206 (178-227) |
| 242; 180 | first | **0.0022** (0.0017-0.0022) | 0.67 (0.54-0.73) | 219 (206-226) | 220 (210-227) |
| 0; 180 | first | **0.0018** (0.0016-0.0028) | 0.27 (0.26-0.31) | 225 (209-227) | 225 (212-234) |
| 1; 180 | first | **0.0020** (0.0015-0.0022) | 18.1 (15.6-21.8) | 213 (206-231) | 231 (218-246) |
| 12,001, 12,000, 6,000; 18,000: 6,001 payments | first | **0.0024** (0.0020-0.0035) | | | |
| | all | **0.35** (0.32-0.41) | | | |

- **Most of the 0.002 ms is reading the request and printing the reply.** An empty page costs 0.0017 ms, for every engine that needs no search for it. So the small differences in the arithmetic column shouldn't be read as costs of the enumerator.
- **The first payment costs the same for bounds a hundred times larger.** The searches weren't run there, since their tree has some 72 million leaves.
- **The plain search is the fairer rival, not the pruned one** (found in CA22P). It gives a first payment 41 times faster than the pruned client here, and the arithmetic is some 2,700 times faster again.
- Live data stay at 0.05 MB, what the program needs for an empty page ([`memory.txt`](../../agda/ca23m/memory.txt)). Allocation for all 61 payments: 0.026 MB, against 511 MB pruned and 45 MB plain.

## 6. How it was measured

- **Correctness first.** 59,002 compiled requests agree with CA20M's account in Python, which draws number by number and knows no formula: every fuel up to one more than enough for 970 small searches, and 196 pages of large ones. For the 6 huge pages the expected list tries every `y` in turn.
- **Counts** come from a program of its own, built with `-O0 -fhpc`, one process for each request ([`recorded.txt`](../../agda/ca23m/recorded.txt)). They also show that no engine enters another one's search.
- **Times** come from GHC's runtime, in a program with Agda's usual flags and `-rtsopts`. 74 requests in alternating order over the rounds, a fresh process each, after a warm-up. Quick requests are repeated within one process, up to 2,000 times, and the start of the process isn't counted. Every output is compared. The limits were 60 s and 4 GB of heap; none was reached. Nothing else ran.
- **Live data** are the most that a full collection found, one after each 256 kB of allocation, apart from the times.
- **Version.** The sources of the base, Intel Xeon at 2.1 GHz with four processors. All samples are in [`raw.csv`](../../agda/ca23m/raw.csv), the full tables in [`table.txt`](../../agda/ca23m/table.txt).

## 7. Recommendation

1. **Use the arithmetic list for the fee query wherever its answers are wanted,** complete or by the page. It has every property of the search's reply. Keep the generated query as the specification.
2. **A next step could be a general form:** which linear sums over two draws have a falling price, so that the same argument applies. `change` without the fee is the obvious second case.

No decision of Tim's is needed for this step to land.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca23m/run.py check'` compares and counts, in about six minutes. CI doesn't run it.
- The same with `measure 7 <file>` and `memory`; `python3 agda/ca23m/run.py table agda/ca23m/raw.csv` prints the table from the samples.
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca23m/roots.txt)`.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
