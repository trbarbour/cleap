# Report: step CA32G (the mass of a pair of blocks as a product)

28 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA32.md` (PR 1315), CA32G · Trace [`doc/trace/CA32G.md`](../trace/CA32G.md) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` · Sources [`agda/clients/CA32G/`](../../agda/clients/CA32G), [`agda/test/refused/CA32G/`](../../agda/test/refused/CA32G), [`agda/ca32g/`](../../agda/ca32g)

## 1. Answer

**The mass of a pair no longer needs a list of tuples,** if the weight of a tuple is a product with one factor for each visible position. The computed number is the listed one, for every block and pair and for every table of natural weights, zeros included. This is proved, and no further restriction is needed.

**CA31G's limits become fast.** For ten blocks of 256 tuples they take 11 ms as products and 5.3 s from lists, and listing the union takes 141 ms. For 20 blocks it is 25 ms against 280 ms for the union. Starting the program takes 4 ms of each number.

**The formula.** CA27F's joint block says what both blocks show. Its solved conditions fix some positions and tie the others into free classes. A fixed position gives the weight of its bit. A class gives the sum of two products over its positions, one for each value of its name, with the weights turned where the position shows the negation. The mass is the product of all these.

**A hidden class gives no factor.** It has two rows for the same tuple. Counted like a seen class, with the weights 1 and 1, it would double every mass.

**The one restriction is the product itself.** The weight "1 if two positions are equal, else 0" has no such table, and that is proved. For such weights CA31G's lists remain.

**Recommendation:** use the product form wherever one table of weights is given for the positions. It makes CA31G's limits cheaper than listing the union.

## 2. How it works

| Module | Content |
| --- | --- |
| `Product` | The weight of a tuple, the mass of a store, a block, a pair, and the limits. No proof |
| `Exact` | The theorems |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison prints. Not in the verified core |

**The names are gone through once,** as in CA24K's count of classes. A name that is defined is replaced by its form. A free name that some position shows is a class: its positions give the two products (`seen-pair`), and weigh 1 from then on (`others`). A free name that no position shows is passed over.

**Triples need nothing new.** The joint block of a pair is a block, so CA30D's sums over the forest's parts work with these masses.

## 3. What is proved

For all numbers of positions, blocks, families and tables of weights.

| Statement | Name |
| --- | --- |
| The mass of the tuples of a store, each once, is the product | `image-mass` |
| **The mass of a block is CA31G's,** the sum over its different tuples | `PRODUCT` |
| **The mass of a pair is the sum over any list of what both show** | `pair-right` |
| Blocks that show the same tuples have the same mass, whatever their names and conditions | `same-shown` |
| The two limits are CA31G's, number for number | `same-limits` |
| **The limits hold for the mass of the union** | `limits-hold` |
| The product is CA29F's formula for a whole store, where a seen class weighs what its positions weigh, and a hidden one 1 and 0 | `as-classes` |
| No table gives the weight "both bits are the same" | `no-table` |

`as-classes` says how far CA29F's formula is right here. CA29F weighs rows, and there a hidden class counts with the sum of its two weights. For visible tuples that sum has to be 1.

## 4. Controls

The first position weighs 2 or 3, the second 5 or 7.

| Case | Mass, by hand | Name |
| --- | --- | --- |
| **A free hidden bit** | 2 + 3 = 5. All classes: 10 | `hidden` |
| The hidden bit is 1 in one block and 0 in the other | 5 | `hidden-apart` |
| Both positions free, equal, or **flipped** | 60; 2·5 + 3·7 = 31; 2·7 + 3·5 = 29 | `related` |
| A pair with one tuple in common, and one with none | 21 and 0 | `pairs-of` |
| **One name at three positions,** the third weighs 1 or 4 | 2·5·1 + 3·7·4 = 94. Three names: 300 | `repeated` |
| **A weight 0** | 36, and 0 for a block of two tuples that weigh nothing | `zeros` |
| No position, with a row and without | 1 and 0 | `no-position` |
| Four blocks in turn | Limits 50 and 79, the union weighs 50 | `in-limits` |

| Wrong account | Refused file |
| --- | --- |
| The hidden class with the weights 1 and 1 | `HiddenTwice` |
| The flipped position with its weights not turned | `NotTurned` |
| Each position summed by itself, though they show one name | `PositionsApart` |
| A weight that is no product, in place of a table | `WeightNoProduct` |

I also planted nine faults in copies of `Product` and `Exact`. Agda refused each of them.

## 5. Compiled

[`agda/ca32g/run.py`](../../agda/ca32g/run.py) has two accounts in Python. One is CA31G's and lists all rows. The other ties names together, for blocks that are too wide to list. The two agree on all small families.

**3,000 families of blocks agree** in the masses of blocks, edges, pairs and triples, in both limits, as products and from lists, and in the sizes. In 1,035 a block shows one name twice, in 2,536 a name is hidden, in 1,318 two names differ, and in 993 a weight is 0. In 377 the pairs have tuples in common that all weigh nothing. On purpose wrong, with the weights 1 and 1 for hidden classes: other limits for 1,213 families.

**Sizes on the way,** over all pairs of a family:

| Family | Names of the joint blocks | Their conditions | Seen classes | Tuples not listed |
| --- | ---: | ---: | ---: | ---: |
| 3 blocks with the same 256 tuples | 96 | 72 | 24 | 768 |
| 10 blocks with the same 256 tuples | 1,440 | 1,080 | 360 | 11,520 |
| 20 blocks with the same 256 tuples | 6,080 | 4,560 | 1,520 | 48,640 |
| 3 blocks of 64 positions | 768 | 672 | 144 | 844,424,930,131,968 |

A joint block has the names and conditions of both blocks, and one condition for each position. The numbers themselves stay small: the limits for 64 positions have 29 digits. A class makes two products over its positions, so no number is greater than the product of all p + q, if each such sum is at least 1.

**Work in the running program,** by GHC's own counting:

| Family | Conditions told to the store: products, lists | Steps along positions for the weights | Steps along lists of tuples |
| --- | ---: | ---: | ---: |
| 3 blocks with the same 256 tuples | 208, 298,640 | 1,632 | 3,084 |
| 10 blocks with the same 256 tuples | 2,896, 3,748,632 | 14,960 | 28,270 |
| 10 blocks, two images in turn | 2,762, 1,768,516 | 7,140 | 7,781 |

**Times** in milliseconds for one request in a new process: median (least to most) of seven rounds after a warm-up, the order mixed. A process without a request takes 4.0 (3.7 to 4.4).

| Family | Limits as products | Limits from lists | Listing the union |
| --- | ---: | ---: | ---: |
| 3 blocks with the same 256 tuples | 5.3 (4.9 to 5.8) | 333 (331 to 337) | 45.0 (43.9 to 46.7) |
| 3 blocks, two images of 128 tuples in turn | 4.8 (4.4 to 5.5) | 129 (126 to 141) | 38.1 (38.0 to 40.9) |
| 10 blocks with the same 256 tuples | 11.3 (10.2 to 12.0) | 5,279 (5,125 to 7,272) | 141 (140 to 272) |
| 10 blocks, two images of 128 tuples in turn | 9.8 (9.2 to 10.4) | 2,057 (1,992 to 2,348) | 115 (112 to 118) |
| 20 blocks with the same 256 tuples | 24.9 (24.2 to 26.2) | not run | 280 (277 to 331) |
| 20 blocks, two images of 128 tuples in turn | 22.4 (21.6 to 26.7) | not run | 224 (219 to 231) |
| 3 blocks of 16 positions | 7.3 (7.0 to 10.3) | not run | not run |
| 3 blocks of 32 positions | 12.1 (11.4 to 12.9) | not run | not run |
| 3 blocks of 64 positions | 33.9 (31.6 to 35.2) | not run | not run |

"Not run" stands where lists would take too long: about 20 s for 20 blocks, by CA31G's report, and more for 16 positions and up.

- **The limits as products are 8 to 12 times faster than listing the union** here, where from lists they were 3 to 37 times slower.
- **They allocate little:** 24 MB for ten blocks against 29.9 GB from lists. Live data stays under 1 MB in all cases.
- **The time grows with the pairs and triples,** and with the names times the positions. 64 positions, whose tuples nobody could list, take 34 ms.

Four processors, a load of 1.00 before the start. While the timing ran I only edited files on that machine. All cases are in `times.txt`, and all rounds in `raw.csv`.

## 6. Limits

- One table for all blocks. Blocks with weights of their own still need CA31G's check for a common weight.
- Weights at hidden names aren't covered. A hidden name whose two weights don't add up to 1 changes the mass of each tuple, as in CA31G.
- The steps grow with the names times the positions, for each pair, and with the number of triples in the forest's parts.
- The limits are only as close as CA31G's. Equality still asks that the tuples of positive weight are linked.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=be9e3a710e05983cd126d2d6187236abf04083e6 agda/scripts/check.sh` | Passed, all 13 parts, in one tree with the files of CA32I and CA32J, which share nothing with these |
| `agda/caf2/run.sh roots $(cat agda/ca32g/roots.txt)` | Passed. The three modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca32g/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the steps and sizes. **Measured:** the times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python accounts.
