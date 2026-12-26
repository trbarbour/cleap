# Report: step CA22P (join the fee client with its certificate)

26 December 2026 · Claude for Timothy Barbour · Brief: CA22P in `doc/TASK-AGDA-CA22.md` (PR 753) · Builds on [CA20M](REPORT-CA20M.md), [CA21M](REPORT-CA21M.md) and [CA21O](REPORT-CA21O.md) · Trace [`doc/trace/CA22P.md`](../trace/CA22P.md) · Base `3cbcb9a397470483571747086019cb140341c77d` · Sources [`agda/clients/CA22P/`](../../agda/clients/CA22P), [`agda/test/refused/CA22P/`](../../agda/test/refused/CA22P), [`agda/ca22p/`](../../agda/ca22p)

## 1. Answer

**The two parts fit together without a new hypothesis.** Every page that the fee client returns has the certificate of the generated source, the arithmetic of the fee, the order and the direct status. This holds for every target, both bounds and every budget. The statements at the end mention no search.

**The gains that CA21M measured for `change` don't carry over:**

- **With the fee, pruning brings nothing if all 61 payments are read:** 250 ms, against 289 ms for the reference, with 11 times the allocation.
- **For the first payment the plain search is twice as fast as the pruned one,** 5.5 ms against 11.6 ms. Reading on demand and the direct status make the difference here, not the solver. The plain page has the same theorem now (`plainly-same`).
- **Pruning still wins if no payment exists or if it is found late.** For a target below the fee it takes 0.28 ms instead of 219 ms.
- **For the guard without a certificate, the fallback is right and slow:** 62 to 65 ms against 4.4 ms for the reference.

## 2. The contract, and the scope of each theorem

`Client.with-fee i n t b c k m` is a reply: at most `n` payments behind the first `i`, and a status. A payment `(x , y)` has `x` ones and `y` twos and pays `(y + (y + 1)) + x`. `b` and `c` bound them, `k` is the solver's budget and `m` the fuel.

| Statement (in `Right`) | Fuel | Guard |
| --- | --- | --- |
| **The reply is that page of the certified outcome** (`with-fee-right`) | every | the fee |
| **Every pair on a page is an answer of the source and pays the target with the fee,** within both bounds (`page-source`, `page-pays`) | every | the fee |
| CA20M's whole reply has CA21O's certificate for the source term (`client-certified`) | every | the fee |
| The reply equals CA21O's formula, which has no tree (`at-every-fuel`) | every | the fee |
| **The status is the rule's, and is `exhausted` exactly if `b + c ≤ m`** (`status-is`, `exactly-paid`) | every | the fee |
| A target above every coin and the fee gives an empty page, with the rule's status (`above`) | every | the fee |
| **The page is that of the ordered list `paying t b c`** (`in-order`) | `b + c ≤ m` | the fee |
| If the status says `exhausted`, every way to pay is among the payments (`nothing-missing`) | implied | the fee |
| The reply is a page of the search of the guard's tree (`some-right`) | every | any sum over the draws and given numbers |

**What isn't covered.** The last line ends at a tree. For the partial guard nobody has proved a link to a source term, so the client's reply for it has no certificate. With less fuel than `b + c` the payments on a page are right, but which ones are missing is said only by the formula, not by a statement about the source.

## 3. The cases of the brief

At most four ones and two twos unless noted. All are by `refl` in `Controls`.

| Case | Reply |
| --- | --- |
| Target 5, fuel 6: the price | `(0 , 2)`, `(2 , 1)`, `(4 , 0)`, exhausted |
| Target 5, fuel 5: one unit short | the same payments, cut |
| Target 4, first payment, fuel 6 and 5 | `(1 , 1)`, exhausted; `(3 , 0)`, cut. The last unit changes which payment is first |
| Target 0, below the fee | none; exhausted with 6, cut with 5 |
| Target 9 and 10 | `(4 , 2)`; none |
| `y` stands twice in the sum | drawn once and paid once, so 6 units and not 8 (refused: `PaidPerUse`) |
| Partial guard `t = 1 + x`, target 9, two of each, fuel 2 | none, exhausted. The rule would say cut |

**The faulty client** uses the rule for every guard. It has the right type, and `no-fallback-wrong` refutes it. The refused files `PageWithoutFee` and `OrderOfChange` claim a payment without its fee, and the order of CA11H's query.

## 4. Partial and full consumption

**Nodes entered,** counted by GHC. "First" is the first payment, "all" all of them.

| `t`, `b`, `c`; fuel 180 | Page | **Client** | CA20M's client | Plain search, lazy | Reference |
| --- | --- | ---: | ---: | ---: | ---: |
| Fee; 121, 120, 60: 61 payments | first | **247** | 11,464 | 364 | 22,261 |
| | all | **11,464** | 11,464 | 22,261 | 22,261 |
| Fee; 241: the highest | first | **9** | 9 | 6 | 16,653 |
| Fee; 242: too high | first | **1** | 1 | 16,651 | 16,651 |
| Fee; 0: below the fee | first | **1** | 1 | 16,651 | 16,651 |
| Fee; 1: the fee alone, the last leaf | first | **424** | 424 | 16,831 | 16,831 |
| Partial; 61, 120, 60 | first or all | **244** | 244 | | 422 |

**Times** for a page with its status, in ms, collections included. Median of seven rounds, and the range.

| `t`, `b`, `c`; fuel 180 | Page | **Client** | CA20M's client | Plain search, rule | Reference, own status |
| --- | --- | ---: | ---: | ---: | ---: |
| Fee; 121, 120, 60 | none | **0.0019** (0.0016-0.0021) | 0.0021 (0.0018-0.0022) | 0.0020 (0.0015-0.0025) | 284 (275-289) |
| | first | **11.6** (10.6-12.0) | 240 (232-253) | 5.50 (4.69-5.93) | 279 (260-290) |
| | middle | **184** (161-203) | 257 (234-282) | 172 (166-184) | 288 (227-291) |
| | all | **250** (214-254) | 238 (232-280) | 283 (228-290) | 289 (253-290) |
| Fee; 241 | first | **2.24** (2.04-2.54) | 2.55 (2.10-2.88) | 0.027 (0.021-0.029) | 227 (217-228) |
| Fee; 242 | first | **0.65** (0.58-0.92) | 0.60 (0.54-0.68) | 226 (204-264) | 213 (199-246) |
| Fee; 0 | first | **0.28** (0.24-0.31) | 0.26 (0.25-0.30) | 214 (177-226) | 219 (199-229) |
| Fee; 1 | first | **16.5** (14.6-18.2) | 17.8 (16.3-22.4) | 219 (202-239) | 225 (183-232) |
| Partial; 61, 120, 60 | first | **62.3** (60.9-67.9) | 62.7 (58.7-71.4) | | 4.40 (3.92-5.55) |
| | all | **64.9** (61.7-65.8) | 64.8 (60.5-70.0) | | 4.43 (4.15-4.87) |

- **Why pruning gains so little here.** The guard asks for the twos first and uses them again for nothing. So the reference has 22,261 nodes, where CA11H's query had 249,061. The pruned walk still enters half of that, and each of its nodes costs more. For all 61 payments it allocates 510 MB against 45 MB.
- **What the direct status saves doesn't depend on that.** The reference with its own status takes about 280 ms for every page, also for the empty one.
- **With one unit of fuel less** the times are the same within the spread.
- **The first answer forces the whole search** for targets 0 and 242, which have none, and for 1, whose payment is the last leaf.
- **The fallback can't be read in part.** CA20M's settled walk returns payments and status in one strict value. So even an empty page without its status walks the whole tree, 4.4 ms. The status costs another 58 ms, for settling 61 skipped subtrees. The reference is cheaper for both.

Live data stay below 2.3 MB for every request, 0.43 MB for the client's first payment and 0.09 MB for the plain search's ([`memory.txt`](../../agda/ca22p/memory.txt)).

## 5. How it was measured

- **Correctness first.** 107,572 compiled requests agree with CA20M's account in Python, which draws number by number and has no rule for the status: 4,850 pages of small payments with the fee and 2,950 with the partial guard, with every fuel up to one more than enough, and 128 pages of large ones. Three faulty statuses are noticed, the rule without the fallback at 425 pages.
- **Counts** come from a program of its own, built with `-O0 -fhpc`, one process for each request ([`recorded.txt`](../../agda/ca22p/recorded.txt)).
- **Times** come from GHC's runtime, in a program with Agda's usual flags and `-rtsopts`. 92 requests in alternating order over the rounds, a fresh process each, after a warm-up. Quick requests are repeated within one process. Every output is compared. The limits were 60 s and 4 GB of heap; none was reached. Nothing else ran.
- **The spread is wider than in CA21M,** up to a quarter of the median. I ran the whole measurement twice, before and after giving the plain page its theorem, and every conclusion above holds in both. The figures are from the second run. Differences below a quarter, such as 250 against 289 ms, shouldn't be relied on.
- **Live data** are the most that a full collection found, one after each 256 kB of allocation, apart from the times.
- **Version.** Measured on the sources of the base, Intel Xeon at 2.1 GHz with four processors. All samples are in [`raw.csv`](../../agda/ca22p/raw.csv), the full tables in [`table.txt`](../../agda/ca22p/table.txt).

## 6. Recommendation

1. **Give a status by the rule, and read on demand, whichever search is used.** Both are proved for the pruned and the plain search.
2. **Don't take the solver as the default for a new guard.** For this one it helps only where few or no payments exist, and that isn't known beforehand. Running both and taking the first that answers would be a study of its own.
3. **For a guard without the rule, use the reference as the fallback,** or measure first. It was 14 times faster here. The settled walk stays right.

No decision of Tim's is needed for this step to land.

## 7. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca22p/run.py check'` compares and counts, in about ten minutes. CI doesn't run it.
- The same with `measure 7 <file>` and `memory`; `python3 agda/ca22p/run.py table agda/ca22p/raw.csv` prints the table from the samples.
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca22p/roots.txt)`.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
