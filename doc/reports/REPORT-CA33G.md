# Report: step CA33G (masses for sums of products)

29 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA33.md` (PR 1378), CA33G · Trace [`doc/trace/CA33G.md`](../trace/CA33G.md) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` · Sources [`agda/clients/CA33G/`](../../agda/clients/CA33G), [`agda/test/refused/CA33G/`](../../agda/test/refused/CA33G), [`agda/ca33g/`](../../agda/ca33g)

## 1. Answer

**The weight of a visible tuple may now be any finite sum of products.** CA32G needed one weight for each position and multiplied them. "Both bits are equal" can't be written that way, and now it is two terms: both bits are 0, or both are 1.

**The computed mass is still exact.** It is the sum over the different tuples of a block, or of a pair of blocks, each with the sum of its terms. This is proved for any list of terms, also none.

**More terms cost little.** All terms go through one walk along the names, and the conditions are solved once. For ten blocks of 256 tuples, the limits take 10.5 ms with one term, 10.8 with two and 16.9 with sixteen. From lists of tuples they take about 5 seconds, and listing the union takes 0.14.

**The upper limit is additive, and the lower one is not.** With one forest for all terms, the upper limit of the sum is the sum of the upper limits. The lower limit of the sum can be smaller than the sum of the lower limits, since a term whose limit would fall below 0 is stopped there. Both are right, and the second is never worse. It costs one walk for each term.

**Terms that overlap add.** With the terms "the first bit is 1" and "the second bit is 1", the tuple 11 weighs 2, and the four tuples together 4. Their union has three. Whoever means a union has to write terms that don't overlap.

**Hidden names don't count.** A tuple counts once in each term, however many rows show it.

**Recommendation:** use the sum wherever a weight joins a few positions, with the terms added first. Where the lower limit comes out as 0 and matters, add the limits term by term instead. Any weight is such a sum, but in general the number of terms doubles with each position, so this pays for a few terms only.

## 2. How it works

| Module | Content |
| --- | --- |
| `Sum` | The masses and limits, and the terms for equal and for different bits |
| `Exact` | The theorems |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison does. Not in the verified core |

**Terms** are a list of CA32G's tables, each with two weights for each visible position. `weighs` adds what the terms give for a tuple.

**One walk** (`products`). CA32G goes through the names of a solved block and keeps one table. Here the same walk keeps a list of tables, and at each free name that is seen every term gets its own factor. A hidden name gives no factor to any of them.

**Equal bits** (`where-equal`). From a table P, one term keeps only the weights for 0 at both positions, and the other only those for 1. All other weights stay as in P. `where-different` does the same with one bit of each kind.

**Two kinds of limits.** `lower-limit` and `upper-limit` put the added masses into CA31G's limits. `lower-by-terms` and `upper-by-terms` add CA32G's limits of the single terms. All have the same forest.

## 3. What is proved

| Statement | Name |
| --- | --- |
| The walk for all terms gives each term CA32G's product | `products-right`, `term-by-term` |
| **The mass is the sum over the different tuples of a block, each with the sum of its terms** | `SUM` |
| The same for a pair, over any list of the tuples that both show | `pair-sum` |
| Blocks that show the same tuples have the same mass, whatever is hidden in them | `only-shown` |
| **Both limits hold for the mass of the union** | `limits-hold` |
| The upper limit is the sum of the terms' upper limits | `upper-additive` |
| The lower limit is at most the sum of the terms' lower limits, and that sum is a limit too | `lower-by-terms-is-more`, `lower-by-terms-holds` |
| **`where-equal` weighs as P where the two bits are equal, and 0 elsewhere** | `EQUAL` |
| Every weight on one position or more is a finite sum | `EVERY` |

The brief asks for bounds by additivity. That is true for the upper one. For the lower one the equation fails, as `terms-first` shows, and the inequality is what holds.

## 4. Controls

| Case | What happens | Name |
| --- | --- | --- |
| **Equal bits: two terms, and one isn't enough** | 1 for 00 and 11, else 0 | `two-are-enough`, `one-is-not` |
| CA32G's table where bits are equal, and where they differ | 31 and 29, together all 60 | `weighted` |
| A position and itself | The whole mass | `itself` |
| **Two terms that overlap** | The sum is 4, the union 3 | `in-both` |
| The union in terms that don't overlap | 3 | `without-overlap` |
| **One position, a hidden name, two terms** | 10, and not the 20 of all rows | `hidden`, `shown-instead` |
| Four blocks that take turns, weighed by equal bits | All limits are the mass, 21 | `equal-alone` |
| **Five blocks, two terms, no edge in the forest** | Lower limit 0 if terms are added first, 1 if limits are. The mass is 2 | `terms-first` |

| Wrong account | Refused file |
| --- | --- |
| Terms that overlap, taken for their union | `UnionOfTerms` |
| A tuple counted for each of its rows | `RowsCounted` |
| A weight for a hidden name | `HiddenPosition` |
| The lower limit as a sum over the terms | `LowerIsNotAdditive` |

I also planted eight faults in copies of `Sum` and `Exact`, such as counting a hidden class twice, weighing a position again, or leaving out one of the two indicators. Agda refused all eight.

## 5. Compiled

[`agda/ca33g/run.py`](../../agda/ca33g/run.py) compares with two accounts: one lists the rows of each block, and for wide blocks CA32G's account ties names together, once for each term.

**3,000 families of blocks agree,** with up to four terms: the masses of blocks, edges, pairs and triples, both kinds of limits, the same from lists, and the mass of the union. 466 have no term, 1,989 two or more, and 2,512 have a name that isn't shown. In 1,297 families a tuple has weight in two terms, and counting only its largest term gives other limits. In six the lower limit is larger if limits are added. For 766 further requests the program makes the terms for two equal positions itself.

**Work.** For ten blocks with the same 256 tuples:

| Terms and way | Joint blocks | Conditions told to the solver | Older names put in | Weights of a class | Steps along tuples |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 126 | 2,896 | 30,208 | 7,920 | 0 |
| 2, one walk | 126 | 2,896 | 30,208 | 15,840 | 0 |
| 16, one walk | 126 | 2,896 | 30,208 | 126,720 | 0 |
| 16, each term alone | 2,016 | 46,336 | 483,328 | 126,720 | 0 |
| 16, from lists | 126 | 3,748,632 | 0 | 0 | 28,270 |

**Time.** Milliseconds for one request in one new process, starting included: median (least to most) of seven rounds after a warm-up, the order mixed. A process without a request takes 3.8 (3.4 to 4.2). Two terms are one table where the last two bits are equal.

| Family | Terms | One walk | Each term alone | Limits from lists | Union listed |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10 blocks, the same 256 tuples | 1 | 10.5 (9.4 to 13.3) | 10.8 (9.2 to 11.2) | 4,935 (4,785 to 5,171) | 136 (117 to 140) |
| | 2 | 10.8 (9.2 to 11.8) | 14.5 (11.9 to 19.4) | 5,008 (4,803 to 5,096) | 139 (135 to 142) |
| | 4 | 11.7 (9.9 to 12.6) | 23.0 (20.9 to 31.7) | 4,674 (4,494 to 5,082) | 136 (113 to 141) |
| | 16 | 16.9 (13.8 to 24.1) | 71.3 (68.8 to 74.2) | 5,136 (4,812 to 5,181) | 140 (129 to 149) |
| 10 blocks, two images of 128 in turn | 2 | 9.6 (8.7 to 13.0) | 12.5 (11.3 to 17.9) | 1,927 (1,866 to 1,990) | 110 (90 to 114) |
| | 16 | 13.2 (12.1 to 13.6) | 56.9 (54.0 to 65.3) | 1,955 (1,877 to 2,017) | 114 (104 to 117) |
| 3 blocks of 64 positions | 1 | 29.8 (26.6 to 32.1) | 30.3 (28.2 to 32.7) | | |
| | 2 | 32.0 (29.3 to 34.0) | 50.5 (45.3 to 52.2) | | |
| | 16 | 67.9 (59.8 to 70.3) | 329.7 (299.9 to 343.3) | | |

**What this says:**

- **The price of a term is its own arithmetic.** Solving and going through the names is done once.
- **Term by term costs the whole walk each time,** for a lower limit that is seldom better. It was better in 6 of 3,000 small families.
- **Lists don't care about the number of terms,** since most of their time goes into finding the tuples.

Four processors, and nothing else ran beside it. All cases are in `times.txt`, all rounds in `raw.csv`, and the counts in `recorded.txt`.

## 6. Limits

- Weights are natural numbers, so terms can only add. A union by inclusion and exclusion would need a minus.
- `EVERY` may need a term for each choice of bits at all positions but one. It says that nothing is left out, not that it is cheap.
- One forest serves all terms. A forest for each term could give better limits, and this wasn't tried.
- The number of terms is the caller's. Nobody looks for a shorter sum with the same weights.
- Blocks that bring weights of their own still need CA31G's common weight.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=5a3df3da925f27308e7ec899c02aec2e32423e3e agda/scripts/check.sh` | Passed, all fourteen parts, on the base with CA33I, CA33J and CA33G together. I ran the parts one or two at a time |
| `agda/caf2/run.sh roots` with the three modules named in `agda/ca33g/roots.txt` | Passed. They reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca33g/run.py record'`, and `time` | As in section 5. By hand, not in CI |
| `python3 -m mypy --strict run.py` | Passed |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the counts. **Measured:** the times. **Trusted for section 5 only:** the parts of the program that read and print, Agda's compiler, GHC and the Python accounts.
