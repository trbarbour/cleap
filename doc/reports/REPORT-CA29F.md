# Report: step CA29F (weigh a partial result by products)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA29.md` (PR 1148), CA29F · Trace [`doc/trace/CA29F.md`](../trace/CA29F.md) · Base `b19ded70933e805712f383c5b68402905aaaf960` · Sources [`agda/clients/CA29F/`](../../agda/clients/CA29F), [`agda/test/refused/CA29F/`](../../agda/test/refused/CA29F), [`agda/ca29f/`](../../agda/ca29f)

## 1. Answer

**If each free class has a weight for `false` and one for `true`, and a row weighs the product, then all rows of a tuple together weigh a product too.** No row has to be made for it.

| A free class is | Its factor |
| --- | --- |
| Seen: a selected coordinate depends on it | The weight of its bit, which the tuple fixes |
| Hidden | The sum of its two weights |

It is proved equal to the sum of the row weights over CA27E's extensions, for all conditions, selections and weights, zero included. For an attainable tuple those are exactly the satisfying rows that show it.

**The hidden factor is the same for every tuple.** Two tuples of one block differ in the fixed factor only.

**A weight that ties two classes together is out of reach.** The weight "1 if two free names are equal, else 0" is no such product (`no-pairs`).

## 2. How it works

`Table` has two numbers for every name. The store that CA13H makes from the conditions keeps those of its free names, and the others count for nothing. `Weights` is what is left: one pair for each free class.

The class's bit is the bit of its free name. A coordinate that shows the opposite is turned first, as in CA27E. The names are gone through once, from the newest to the oldest.

| Module | Content |
| --- | --- |
| `Weights` | The part that runs: `row-weight`, `fibre`, the two factors `fixed` and `hidden-sum`, `whole` for all rows, `tuple-weight` for the caller's conditions. No proof |
| `Exact` | The theorems |
| `Controls` | Closed cases with numbers written by hand, and what goes wrong |
| `Program` | What the compiled comparison prints. Not in the verified core |

## 3. What is proved

For all stores, selections, weights W and tuples v:

| Statement | Name |
| --- | --- |
| **The product is the sum of the row weights over all choices of the hidden bits** | `over-choices` |
| It is CA27E's `weight-of`, the sum over the list of extensions | `fibre-right` |
| For the caller's conditions, if they have a store, `tuple-weight` answers that sum | `tuple-weight-right` |
| **For an attainable v the list summed over has exactly the satisfying rows that show v** (CA27E) | `over-rows` |
| The product is the fixed factor times the hidden one, and the hidden one doesn't mention v | `parted` |
| The rows of the store together weigh the product of all sums | `whole-right` |
| If all weights are one, v weighs 2^h, its number of rows | `ones-count` |
| For two free names, the products over the two diagonals are equal | `diagonals` |

That each row is in the list once follows from CA27E's `bits-back`. If the conditions contradict each other, `tuple-weight` says `nothing`; closed cases show it.

## 4. Controls

Three names a, b and c, of which c is the newest. The weights are 1 and 2 for a, 3 and 4 for b, 5 and 6 for c, with `false` first.

| Case | Conditions | Selected | Tuple | Weight |
| --- | --- | --- | --- | --- |
| One seen, two hidden | None | a | 1 | 2 · (3 + 4) · (5 + 6) = 154 |
| Nothing selected | None | None | Empty | 3 · 7 · 11 = 231 |
| **Complemented occurrence** | a ≠ b | b | 1 | a is 0: 1 · 11 = 11 |
| The same with equal names | a = b | b | 1 | a is 1: 2 · 11 = 22 |
| A name and its opposite, both selected | a ≠ b | a, b | 0, 1 | One factor: 1 · 11 = 11 |
| **Position selected twice** | None | b, b | 1, 1 | 4 · 3 · 11 = 132, as for b alone |
| Decided class | a is 1 | b | 1 | 4 · 11 = 44: a has no factor |
| Conflicting conditions | a is 1, a is 0 | b | 1 | None |

**Zero factors.** A tuple that some row shows can weigh nothing: by its own bit (a's weight for `true` is 0), or by a hidden class with two zeros. One zero in a hidden class only takes that half away: 1 · 7 · (0 + 6) = 42.

**A tuple that no row shows still gets a number.** For b selected twice with the bits 1 and 0 it is 99, the weight of the tuple 0, 0. So a caller who doesn't know that the tuple is attainable has to ask that first, by CA27E's `shown-test`. A zero weight doesn't answer it, and neither does a weight above zero.

**The correlated weight.** For products, w(0,0) · w(1,1) = w(0,1) · w(1,0). The weight "equal or nothing" has 1 on the left and 0 on the right. Pairs of ones give each name alone the same proportions, but they give 4 for all rows, where the correlated weight gives 2 (`margins`).

| Wrong account | Refused file |
| --- | --- |
| The weight of the shown bit is taken, though the name is the opposite of the free one | `SignForgotten`: 11, not 22 |
| One factor for each coordinate | `CountedTwice`: 132, not 528 |
| The hidden sums are left out | `HiddenForgotten`: 154, not 2 |
| The correlated weight as pairs | `CorrelatedAsProduct`: 1, not 0 |

Each has an accepted twin beside it. I also put eight faults into copies of `Weights`: a pair read the wrong way round, a hidden class with one of its weights only, a tuple not turned, a seen class without its weight, a defined name not rewritten, a seen class in the hidden factor too, a class left out of all rows, and a class left out of a row. Agda refuses the theorems for each.

## 5. Compiled

[`agda/ca29f/run.py`](../../agda/ca29f/run.py) compares the program with an account in Python that adds up rows one by one and knows no store. The conditions and rows are those of CA27E's landed account. **5,000 requests agree** in the weight by the product and by the extensions, in both factors, in the sum over the rows that show the tuple, and in the weight of all rows. There are up to seven names, five conditions and four coordinates. In 2,989 a row shows the tuple; in 539 of these the tuple weighs 0, and in 1,399 it weighs more and a class is hidden. In 485 no row shows it, and in 1,526 the conditions contradict each other. 1,714 select a name twice. A program that forgets the signs gives another weight in 149, so the comparison would notice it.

Milliseconds for five equal requests in one new process: median (least to most) of seven rounds after a warm-up, the order mixed. A process without a request takes 4.13 (3.90 to 4.23).

| Names | Rows of the tuple, of all | Product | Sum over extensions | Sum over all rows |
| --- | --- | ---: | ---: | ---: |
| 16 free, 8 selected | 256 of 65,536 | **4.23** (4.00 to 4.43) | 14.66 (14.04 to 15.55) | 75.11 (73.88 to 77.30) |
| 16 free, all selected | 1 of 65,536 | 4.30 (4.10 to 5.12) | 4.61 (4.08 to 5.11) | 80.72 (78.02 to 82.38) |
| 16 free, none selected | 65,536 of 65,536 | **4.23** (3.93 to 4.98) | 294.59 (292.16 to 299.85) | 169.06 (166.95 to 171.08) |
| 16, opposite in pairs, 4 selected | 16 of 256 | 4.38 (4.08 to 4.86) | 5.08 (4.87 to 5.59) | 5.05 (4.93 to 5.42) |
| 64 free, 32 selected | 2^32 | 6.16 (5.97 to 6.74) | Not run | Not run |
| 128 free, 64 selected | 2^64 | 9.04 (8.60 to 9.99) | Not run | Not run |
| 256 free, 128 selected | 2^128 | 19.05 (18.26 to 19.87) | Not run | Not run |

**The product hardly shows above the empty process with 16 names.** With one row for the tuple it gains nothing that can be told from the noise.

By GHC's counts the product goes through each name once: 17 entries for 16 names, 257 for 256. What grows is the rewriting of the selected coordinates for each older name, 120 for 16 names and 32,640 for 256. That is at most the number of names times the number of coordinates, read from the definitions and the entries and not a theorem here. The sum over extensions weighs 1,114,112 names for the 65,536 rows.

**Memory.** For five requests with 16 free names the product allocates 0.3 to 0.7 MB. The extensions take 41 MB with 8 names selected and 1,088 MB with none; all rows take 171 and 249 MB. The most live data that a collection saw is 0.4 MB for the product with 256 names, and 2.2 MB for all rows with none selected. This is what GHC reports with `-t`, and it depends on when a collection runs.

All rows are in `times.txt`, all rounds in `raw.csv`. Four processors. My other checks were stopped during the run. The load of 10.95 that is recorded is the average of the minute before.

## 6. Limits

- One block, and Boolean names with the conditions of CA13H's language: a bit, equal, different.
- **The pair belongs to the class's free name, and which name that is depends on the store.** In the 5,000 requests it is always the oldest name of the class. `Table` lets a caller give a pair for every name, but the pairs of the others are ignored without a message. A caller who has a weight for each name has to multiply them for the class first. That isn't done here.
- The weights are natural numbers. They grow with the number of classes, and the time of multiplying large numbers isn't counted.
- Weights of several blocks, or weights that depend on two classes, aren't covered.
- No row is drawn, and nothing here says how likely one is. That would need the weights as proportions and a source of random bits.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=b19ded70933e805712f383c5b68402905aaaf960 agda/scripts/check.sh` | Passed, all eleven parts, in one tree with the files of CA29C and CA29J, which share nothing with these. The parts were run separately on one machine |
| `agda/caf2/run.sh roots $(cat agda/ca29f/roots.txt)` | Passed. The three modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca29f/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the entries. **Measured:** the times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.
