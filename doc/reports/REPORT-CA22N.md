# Report: step CA22N (the source's certificate feeds the priced product)

26 December 2026 · Claude for Timothy Barbour · Brief [`doc/TASK-AGDA-CA22.md`](../TASK-AGDA-CA22.md), CA22N · Trace [`doc/trace/CA22N.md`](../trace/CA22N.md) · Base `768da08115ddf1784b9982a71c1fa44fc60bc8d9`, the first `main` with CA21N (PR 745) · Sources [`agda/clients/CA22N/`](../../agda/clients/CA22N), [`agda/test/refused/CA22N/`](../../agda/test/refused/CA22N), [`agda/ca22n/`](../../agda/ca22n)

## 1. Answer

**The check on the source is enough for CA20L's product.** CA21N reads a source term and says whether the two fields of a pair share a draw. If it says yes, the product with the fuel that is left gives exactly the ordinary search of the whole program. If it says no, the client does that ordinary search. So the client is right for every source term, every program that translates it, all fuel and all decisions, if the caller says truly what its arguments hold.

**The check costs next to nothing.** One verdict took between about 0.02 and 1.7 µs, since it reads the term and not the tree. CA20L's own test goes through the keys of both trees.

| `loose 60`, everything asked for | ms |
| --- | ---: |
| ordinary search | 1,250 |
| product after CA20L's test on the trees | 48 |
| product after the check on the source | 28 |

**A fixed limit is another question.** CA21N's client gave every second search the whole limit again. For `loose 1` with two units it finds six pairs and says "exhausted", where the search finds two and is cut. Both clients agree whenever the search of the pair isn't cut (`fixed-same`).

## 2. The contract

| Statement | Name |
| --- | --- |
| CA21N's and CA20L's predicates on trees are the same by definition | `to-product`, `to-source` |
| If the values of the two fields share no key, their trees are `Separate` in CA20L's sense | `fields-separate` |
| The client by verdict is the search of the whole program, for CA20L's observers | `by-source-right` |
| The same for pairs, and for pairs with their decisions and spare fuel | `pairs-by-source`, `traces-by-source` |
| The same from any of CA21N's certificates | `certified-pairs` |
| A search that wasn't cut gives the same with more fuel | `more-fuel` |
| If the search of the pair isn't cut, one fixed limit gives the same, searched again or once | `again-same`, `fixed-same` |

**The environment evidence stays a premise.** An open term's arguments may hold choices. The caller names the draws that it has met (`Regions`), says which argument can hold which of them (`Known`), and proves that: the regions are disjoint (`Own`), every key of an argument is where it was said to be (`Holds`), and the program's own region is another one (`Foreign-to`).

**What runs is the verdict only.** The proofs and regions are not needed by the program.

## 3. The queries

| Query | Source | Check |
| --- | --- | --- |
| `loose` | two draws of their own | yes |
| `beside` | one argument in both fields, a plain number | yes |
| `captured` | the same, but the caller has drawn the argument | no |
| `triangle` | the second draw depends on the first | no |
| `wide`, two open arguments drawn apart | each field uses one of them | yes |
| `wide`, one open argument for both parameters | the same term | no |

The last two are one source term with two callers. Only what the caller knows differs. `closed-right`, `open-apart` and `open-same` prove the client right for all of them, for every bound.

## 4. Measurements

Medians of seven rounds after a warm-up, elapsed ms, with about 4 ms for the program's start. Ranges, allocation and every sample are in `recorded/`. The last two columns are CA21N's fixed limit, and answer the question of the pair only where nothing is cut.

| Query | Fuel | Requests in a run | Search | By source | CA20L's test | Fixed limit, once | Fixed limit, again |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `loose 60` | 180 | 1 | 1,250 | 28 | 48 | 23 | 1,223 |
| `loose 24` | 72 | 6 | 109 | 10.6 | 14.4 | 9.9 | 109 |
| `loose 6` | 18 | 200 | 18 | 8.5 | 9.9 | 8.0 | 20 |
| `loose 1` | 3 | 4,000 | 8.0 | 8.4 | 8.6 | 7.6 | 8.6 |
| `loose 60`, cut | 60 | 2 | 392 | 38 | 79 | 42 | 2,429 |
| `loose 60`, cut | 6 | 20 | 4.6 | 5.3 | 428 | 5.4 | 7.6 |
| `wide 4`, apart | 36 | 5 | 7.4 | 4.5 | 29 | 4.4 | 7.5 |
| `wide 4`, one argument | 36 | 5 | 4.6 | 4.9 | 5.0 | – | 4.5 |
| `captured 12` | 36 | 10 | 11.7 | 12.1 | 11.7 | – | 11.7 |
| `triangle 60` | 120 | 5 | 97 | 104 | 105 | – | 105 |

- **The remaining fuel costs about a fifth more** than the fixed limit at `loose 60`, 28 ms against 23. The record needs its prices, and each first answer selects by them. Where the limit cuts, the fixed limit gives more pairs, so those times don't compare the same work.
- **CA20L's test goes beyond the fuel.** With 6 units it takes 428 ms where the search takes 4.6, because it reads both whole trees. The check on the source has no such cost.
- **After a no** the client was up to a sixth slower than the search at small bounds, and 7 % slower for `triangle 60`. Its search carries the decisions of the way along.
- **Break-even** is near the bound 1.

**The verdict alone.** 200,000 verdicts in one run, in turn on the query and on `loose`. The time for one is computed from the medians, less the start:

| Term | One verdict, µs |
| --- | ---: |
| `loose`, `beside` | 0.02 |
| `triangle` | 0.5 |
| `captured` | 0.6 |
| `wide`, either caller | 1.7 |

**Counted calls** in the compiled program. "Steps on keys" are the steps of comparing two keys bit by bit.

| Request | Engine | Steps of search | Steps on keys | Looks at a list of keys | Steps of the check on the source |
| --- | --- | ---: | ---: | ---: | ---: |
| `loose 24`, fuel 72 | search | 16,249 | 2,539,208 | – | – |
| | by source | 49 + 649 | 58,844 | – | 2 |
| | CA20L's test | 49 + 649 | 163,868 | 7,800 | – |
| `wide 3`, apart, fuel 27 | search | 1,284 | 16,359 | – | – |
| | by source | 54 + 124 | 1,645 | – | 17 |
| | CA20L's test | 54 + 124 | 91,966 | 29,700 | – |
| `captured 12`, fuel 36 | search | 2,091 | 86,172 | – | – |
| | by source | 2,091 | 86,172 | – | 7 |

**Memory.** The most live memory for `loose 60`, sampled at collections: 19.6 MB for the search and 1.7 for the client by source.

## 5. Controls

**Closed cases by `refl`,** with results written by hand, for all six queries. Three of them show what the product would do after a wrong yes: 9 pairs instead of 5 for `captured 1`, 6 instead of 3 for `triangle 1`, and 15 instead of 9 for `wide` with one argument.

**Wrong uses are refuted:** the product without a verdict (`verdict-matters`), one limit for all taken for the search (`limits-differ`), an open argument called plain (`false-claim`), and two names for one draw (`two-names`). In the last two the check says yes, and the caller can't give the evidence.

**Three wrong programs are all noticed:** the verdict isn't asked (262 requests differ), every second number gets the whole limit (98), and all arguments are called plain (60).

**Five refused files**, each with an accepted twin: `FixedLimit`, `DependentDraw`, `SharedArgument`, `SameOpenArgument`, `FreshLimitTrace`.

**The compiled programs** agreed with an account in Python, written from the declarations, on 7,930 requests, 22 of them with results written by hand.

## 6. Limits

- **The check is CA21N's,** with its limits: bindings and calls that end in a pair. A pair under a choice, in a recursion or in a variable is refused.
- **It can be too careful.** For the bound 0 `captured` has no key at all. CA20L's test allows the product there, and the source doesn't (`too-careful`).
- **The evidence for open arguments is written by hand** for these two callers. A generator would have to produce it.
- **The verdict is taken at run time,** though it depends on the term only. Doing it once when a program is registered is left open.
- **The compiler may keep a verdict** from one repetition of a request to the next. So its cost was measured on its own, in a loop that changes the term each time.
- **One host, one build.** Agda 2.8.0.2 of the study's pin with its GHC and Agda's own flags, four processors. Time is measured and not proved.

## 7. Recommendation

1. **Ask the source first.** After a yes, use the product with the remaining fuel.
2. **After a no, search in the ordinary way.** A test on the trees may still say yes. Its cost should be bounded by the fuel first.
3. **Don't use one fixed limit in the place of the search,** unless the search is known not to be cut.
4. **Keep the environment evidence in the interface.** The two callers of `wide` have the same source term and need different answers.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca22n/run.py check'`, and `measure 7 raw.csv`, `memory`, `count`, `fault`. Each takes one to five minutes.
- The audit: `agda/caf2/run.sh roots $(cat agda/ca22n/roots.txt)`. Inventory: `agda/caf3/inventory/CA22N.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=768da08115ddf1784b9982a71c1fa44fc60bc8d9 agda/scripts/check.sh`.
- Trusted: Agda and GHC of the pin, `Agda.Builtin.Strict` in the measured program only, and the driver's one postulate for input and output.
