# Report: step CA23K (a budget for the test of independence)

26 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CA23.md`](../TASK-AGDA-CA23.md), CA23K · Trace [`doc/trace/CA23K.md`](../trace/CA23K.md) · Base `ebae4568` · Sources [`agda/clients/CA23K/`](../../agda/clients/CA23K), [`agda/test/refused/CA23K/`](../../agda/test/refused/CA23K), [`agda/ca23k/`](../../agda/ca23k)

## 1. Answer

**The test can have its own budget, and running out of it costs no more than the budget.** The test reads the first tree and then the second one, and stops at a common key or when a budget is used up. Only a complete reading without a common key leads to CA20L's product. Everything else leads to the ordinary search. Both routes give the same pairs in the same order, the same status, decisions and spare fuel, for all trees, budgets and fuel, and without a premise.

**The gain is largest where a client wants little and the tree is large.** For the first pair, with a full second tree of depth 20, CA20L's test takes 1,520 ms. The search takes 4.0, and so does the test with 100 looks. At depth 200 a test without a budget would never end, though every end is within the fuel. The bounded one takes as long as the search, 12 ms.

**A proof from the source is still better than any test.** `loose 60` takes 27 ms with CA21N's verdict, 51 with this test and 1,245 with the search.

## 2. The contract

A **look** reads one node, a split or an end. A **comparison** sets one key beside another. Each has a budget, and neither is the fuel of the search.

| Statement | Name |
| --- | --- |
| "Apart" means that the trees are `Separate`. It took exactly `nodes t + nodes u` looks and `splits t · splits u` comparisons (`asks`) | `apart-means` |
| With at least these budgets separate trees are always found apart | `enough` |
| A key that is reported as common is in both trees | `common-means` |
| The finding is the same for the parts of the trees that the looks can reach (`shown`), whatever stands in the other places | `only-shown`, `shown-small` |
| The pair, and the pair with its traces, equal the search | `bounded-search`, `bounded-traced` |
| The same if a proof is at hand, and then no tree is read | `informed-search`, `informed-traced`; for `loose`: `loose-right`, `loose-traced` |
| A client that wants k pairs gets the first k of the search | `first-right` |

`only-shown` says that a finding doesn't depend on what wasn't read. That the compiled program doesn't compute it either is an observation, by counting (section 4).

**If the looks run out in the first tree, the second one isn't begun** (`wide-left`, for any second tree).

## 3. The fuel is no budget for the test

- **It is too small.** Two separate lines of two splits need four units of fuel for the whole search and ten looks for the test (`fuel-is-no-budget`).
- **It is too large.** A tree of depth 200 is within 200 units, and has 2^200 ends.

CA22K found that a test should not look where the fuel can't reach, and calls the lack of that in CA20L a fault. That is a different limit, and neither replaces the other. This test may waste its budget on nodes beyond the fuel, and then the search is used where CA22K would share. CA22K's test has no limit if the reachable tree is wide. Joining them is work for CA23R, after CA22K is in `main`. I use nothing of it here.

## 4. Measurements

Medians of seven rounds after a warm-up, elapsed ms, with about 4 ms for the program's start. Ranges, allocation and every sample are in `recorded/`. "Ample" is ten million of each. "One look short" and "half the comparisons" are the most wasteful budgets: nearly everything is read, and then the search is used.

| Case | Search | CA20L's test | Ample | One look short | Half the comparisons | 100 looks | Source |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `loose 60` | 1,245 | 46 | 51 | 1,267 | 1,266 | 1,263 | 27 |
| `loose 24`, 6 times | 112 | 15 | 11 | 114 | 114 | 111 | 10 |
| `loose 6`, 200 times | 19.4 | 9.7 | 8.5 | 18.8 | – | – | 8.0 |
| `loose 1`, 4,000 times | 8.1 | 8.6 | 8.0 | 8.4 | – | – | 8.5 |
| two separate lines of 60 splits | 28 | 5.1 | 5.2 | 28 | 28 | 28 | – |
| the same, the common key comes last | 29 | 29 | 29 | 29 | 29 | 29 | – |
| first pair, second tree full, depth 12 | 3.4 | 6.4 | 7.5 | – | – | 3.9 | – |
| depth 16 | 3.9 | 76 | 84 | – | – | 4.0 | – |
| depth 20 | 4.0 | 1,520 | 1,666 | – | – | 4.1 | – |
| depth 200 | 12.2 | not run | not run | – | – | 12.0 | – |
| all pairs with 4 units of fuel, depth 14 | 4.1 | 9.9 | 8.8 | – | – | 3.7 | – |

- **A wasted test costs little.** For `loose 60` it adds 22 ms to 1,245, which is hardly outside the spread. For small requests nothing can be seen.
- **At bound 1 nothing is gained** by any route. At bound 6 the product takes less than half the time.

**Counted** in the compiled program. A look that is refused is counted too, so 101 stands for 100 looks.

| Case | Engine | Looks at the first tree | At the second | Steps on the list of keys |
| --- | --- | ---: | ---: | ---: |
| `loose 24` | ample | 49 | 649 | 8,100 |
| | half the comparisons | 49 | 324 | 4,051 |
| | 100 looks | 49 | 52 | 650 |
| | source | 0 | 0 | 0 |
| lines of 60 | 100 looks | 101 | 0 | 0 |
| common key last, 60 | ample | 121 | 121 | 3,720 |
| first pair, depth 12 | ample | 7 | 8,191 | 16,380 |
| first pair, depth 200 | 100 looks | 7 | 94 | 372 |

For the first pair the search makes the same number of steps with the test in front as without it: 14 at depth 12, and 202 at depth 200. So the fallback computes nothing that the client didn't ask for.

**The order of reading matters.** CA20L looks for each key of the first tree among those of the second. When the common key is the first tree's top one it is found after 61 comparisons, and here after 3,660. The other way round it would be the reverse. I chose the order that never begins the second tree if the first one is too large.

**Memory.** The most live memory for `loose 60`, sampled: 19.5 MB for the search, 1.7 with the product. For the first pair at depth 16: 22 MB with CA20L's test, 0.05 with 100 looks.

## 5. Controls

**Closed cases by `refl`**, with results written by hand: two lines with the exact budgets, and with one look or one comparison less; no budget at all; the common key as the last one, with four budgets; a cut and all traces by both routes; the tree with 2^200 ends on either side.

**Four wrong programs**, all noticed among 14,735 requests.

| Wrong program | Requests that differ |
| --- | ---: |
| looks that ran out are taken for "apart" | 170 |
| comparisons that ran out are taken for "apart" | 26 |
| the product whatever the test says | 480 |
| the search after the test gets the looks as its fuel | 1,296 |

**Six refused files**, each with an accepted twin: `SpentIsApart`, `ComparesForgotten`, `EndsAreFree`, `FuelIsEnough`, `ZeroBudget`, `SecondTreeFirst`.

**The compiled programs** agreed with an account in Python on all 14,735 requests, 22 of them with results written by hand. The account lists the ways of both trees and joins them. It works out the finding from the list of all nodes, and not by walking with a budget.

## 6. Limits

- **A comparison isn't a fixed amount of work.** Two keys are compared bit by bit, up to the first difference or the end of the shorter one.
- **No theorem says that the test pays.** A budget limits the loss. Whether the product gains depends on how often the second tree is searched.
- **The product isn't lazy.** A client that wants one pair and finds small trees apart gets the whole product. Its work is limited by the looks, since both trees were read, but not its number of pairs.
- **Only `loose` is generated.** The lines and the full trees are written by hand.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags, four processors. Time is measured and not proved.

## 7. Recommendation

1. **Ask the source first,** and test only if it says no or can't be asked.
2. **Give every test on trees a budget.** From these figures a look costs less than a microsecond and a comparison about a fifth of one. So 10,000 looks and 100,000 comparisons lose about 30 ms at most. That is an estimate from two sizes.
3. **For the first few answers use a small budget or none.** The product can't be faster than a search that stops early.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca23k/run.py check'`, and `measure 7 raw.csv`, `memory`, `count`, `fault`. Each takes three to ten minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca23k/roots.txt)`. Inventory: `agda/caf3/inventory/CA23K.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=ebae456899639f7dd39a180768dd92b1036548c9 agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
