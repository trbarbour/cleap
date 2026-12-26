# Report: step CA20L (repeated independent search as a product)

26 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CA20.md`](../TASK-AGDA-CA20.md), CA20L · Trace [`doc/trace/CA20L.md`](../trace/CA20L.md) · Base `790d90c` · Sources [`agda/clients/CA20L/`](../../agda/clients/CA20L), [`agda/test/refused/CA20L/`](../../agda/test/refused/CA20L), [`agda/ca20l/`](../../agda/ca20l)

## 1. Answer

**Searching the second number once and selecting from the result is proved equal to the search, and it pays where CA19L's replay did not.** For the generated `loose 60` in one search with limit 120, the time falls from 1,325 ms to 37 ms. With limit 180 it falls from 1,352 to 37 ms. These times include making the record.

CA19L's record fits only callers with the same fuel left, and inside one search hardly any two have the same. The record here keeps the price of every answer, so one record serves every caller with no more fuel than its limit. There is no lookup of a caller's decisions at all, since the two trees have no key in common. That is proved for `loose p` for every bound `p`.

- **Break-even is early.** With one first number, or with `p = 1`, the product costs as much as the search. From `p = 2` on it is faster here.
- **A very low limit loses a little.** At limit 2 the times are 6.9 ms for the search and 8.2 ms for the product, each for 2,000 repetitions.
- **It applies to independent draws only.** The dependent triangle is refused by a test, and the search runs instead.

I recommend the product where independence is proved for the program, as a local step without any shared cache.

## 2. The record

`Priced.gather` goes through the second tree once, under the decisions of the outer caller. It keeps

- every answer in the order of the search, with its **price**, the number of open decisions on the way to it,
- and one number, the **greatest price of any way**. Failed ways count in it, and so does a way that stopped at the limit.

`select` gives a caller with fuel `m` the answers whose price is at most `m`. The caller is cut exactly if the greatest price is above `m`. If it isn't, no price is compared.

**Why failed ways need only one number.** They have no answer to list, but a caller that can't pay for one is cut. The greatest price settles that for every caller at once. Leaving them out is the smallest wrong record I found: one answer at price 1 beside two failures at price 2. A caller with one unit would be told that nothing was left out (`failures-count`).

## 3. The contract

`Separate t u` says that no key of a split in `t` is a key of a split in `u`. For such trees, every limit and every list of the caller's decisions:

| Statement | Name |
| --- | --- |
| The pairs are those of the search of the paired tree: answers, order, number and status | `pairs-right` |
| With each pair's own decisions and spare fuel, they are CA13I's traces of that tree, so a client that goes on sees no difference | `traces-right` |
| The same for any observer that can be computed from an answer, its decisions and the fuel left | `product-right` |
| One record serves any caller that has decided the tree's keys alike and has no more fuel than the limit | `select-right`, `select-search` |
| For the generated `loose p`, for every `p`, without a premise | `loose-right`, `loose-traces` |
| For any two trees, by a test that falls back to the search | `checked-right` |

**Where independence comes from.** The generator gives the two draws supplies on two sides of one place, and `Kics.Supplies.siblings` says that such supplies share no key. `Loose.separate-draws` carries this through the generated recursion for a symbolic bound. So nothing is tested when the program runs.

**The limit is a real premise.** A record made with limit 1 and read by a caller with 2 units doesn't only miss answers. It also says that nothing was left out (`beyond`, `PastLimit`). In `product` this can't happen, since the record is made with the limit of the whole search.

**The decisions of the outer caller** need no premise. The record is made after them, and the first number can't add a decision that the second tree reads.

## 4. Measurements

Medians of seven rounds after a warm-up, elapsed ms. The ranges are in `recorded/measured.txt`, and every sample in `recorded/samples.csv`. All times include a few ms to start the program, and making and keeping the record. "First record" is CA19L's, checked for each caller, with a search on a miss.

**The query as it is:** one search of `loose p` with one limit.

| `p` | Limit | Repetitions | Search | First record | Product |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 60 | 120 | 1 | 1,325 | 1,335 | 37 |
| 60 | 180 | 1 | 1,352 | 1,299 | 37 |
| 60 | 30 | 10 | 86 | 95 | 21 |
| 60 | 10 | 200 | 23 | 38 | 18 |
| 60 | 2 | 2,000 | 6.9 | 14.8 | 8.2 |
| 8 | 24 | 200 | 50 | 77 | 16 |
| 4 | 12 | 800 | 24 | 42 | 13 |
| 2 | 6 | 2,000 | 16 | 36 | 10 |
| 1 | 3 | 4,000 | 12 | 24 | 13 |

**Extra decisions of the caller**, `p = 60`, limit 180:

| Decided before | Search | First record | Product |
| --- | ---: | ---: | ---: |
| The first number, so that one caller is left | 20 | 33 | 19 |
| The first key of the second number | 1,279 | 1,352 | 37 |
| The last key of the second number | 1,332 | 1,463 | 33 |

**Equal limits for all callers**, the case that suits CA19L's record best, `p = 60`:

| Limit | Search | First record | Product |
| ---: | ---: | ---: | ---: |
| 60 | 1,378 | 112 | 36 |
| 120 | 1,318 | 133 | 29 |

- **Break-even.** For `p = 1` and for a single caller the ranges of search and product overlap, so I claim no difference there. At limit 2 the product is slower by about a fifth and the ranges overlap slightly. A record of the second tree is then made for at most two callers that can pay for almost none of it.
- **The test for common keys** adds 13 to 18 ms for `p = 60`, which is half of the product's time. The proof for `loose` saves that.
- **The triangle.** The test finds a common key at once. The time is the search's, 30 ms against 30.

**Memory.** The most live memory, sampled at collections, so each figure is a lower bound:

| `p`, limit | Search | First record | Product |
| --- | ---: | ---: | ---: |
| 30, 90 | 2.64 MB | 0.93 MB | 0.37 MB |
| 60, 180 | 19.54 MB | 5.87 MB | 1.68 MB |
| 90, 270 | 63.86 MB | 17.98 MB | 4.58 MB |

For `p = 60` the record has 1,891 rows. The search holds more, probably because it joins two outcomes at every split and their unread parts stay alive. I didn't look into that further.

**Counted steps.** With GHC's coverage counters, for `p = 60` and limit 180: the search takes 230,701 steps through the tree. The product takes 121 through the first number's tree and 3,781 through the second one's. It selects 115,351 pairs. The second tree has 3,781 nodes, so each was visited once.

**Matched work.** Every engine gives the same pairs in the same order, and the program adds up both numbers, the count and the status. Before measuring, all outputs are compared with an account in Python that shares no code with the program.

## 5. Controls

**Closed cases by `refl`** in `Controls`: the prices, pairs and spare fuel for `loose 1`, a failed way that cuts, a caller past the limit, a decided key, the triangle, and a second tree with 2^200 ways that isn't looked at when no first number is reached.

**Eight refused files**, each with an accepted twin: `FailedWay`, `WholeLimit`, `RecordSpare`, `PastLimit`, `OtherDecision`, `DependentTriangle`, `OtherOrder`, `OncePerValue`.

**The dependent triangle.** Its second number reads the keys that the first one decided. For the bound 1 the product would give six pairs, among them the impossible (0, 1), where the search gives three. `separate` is false there, and `keys-matter` refutes the product without the premise.

**The compiled program** agreed with the account on 3,127 small requests, 16 of them with results written by hand. Three faults were put into it and noticed: failed and stopped ways left out of the greatest price, every caller selecting with the whole limit, and the test for common keys left out.

## 6. Limits

- **One generated family.** `loose` is the only landed generated query I know of with a repeated independent draw. The theorem covers any two trees, but the proof of independence was written for `loose`.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC, Agda's own flags and `-rtsopts`, four processors.
- **Time and memory are measured and not proved.** The measured loop adds up the pairs in executable support (`Program`).
- **All answers.** The program reads every pair. A client that wants the first pair only wasn't measured.
- **All pairs are still made.** The product saves the searching and not the listing. With 115,351 pairs that is most of what is left.
- **Two trees.** A chain of three independent draws would use the theorem twice, and that isn't shown.
- **The program has to be split by hand** into two trees and a pair. For `loose` CA19L's `split-tree` proves by `refl` that this is the generated tree.

## 7. Recommendation

1. **Use the product for independent draws,** as a local step inside one search. It needs no cache, no key of a cache entry and no rule for replacing one.
2. **Get independence from the generator's supplies,** as `separate-draws` does, and not from a test at run time. A next step could derive that proof when a program is generated.
3. **Don't extend CA19L's record** to cover differing limits. For independent draws the prices already do it, and for dependent ones no record fitted.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca20l/run.py check'`, and `measure 7 raw.csv`, `memory`, `count`, `fault`. Each takes one to three minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca20l/roots.txt)`. Inventory: `agda/caf3/inventory/CA20L.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54 agda/scripts/check.sh`. All eight parts and the audit of the four roots passed on this baseline.
