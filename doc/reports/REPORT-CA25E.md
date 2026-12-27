# Report: step CA25E (feasible paid prefixes as a lower number)

26 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA25.md` (PR 927), CA25E · Trace [`doc/trace/CA25E.md`](../trace/CA25E.md) · Base `a5558f9c` · Sources [`agda/clients/CA25E/`](../../agda/clients/CA25E), [`agda/test/refused/CA25E/`](../../agda/test/refused/CA25E), [`agda/ca25e/`](../../agda/ca25e)

## 1. Answer

**The review's lower bound holds. If h paid prefixes of a stopped block can still win, the block has at least h · w winners,** where w is CA23F's factor: 2 to the number of requested open keys that the block doesn't draw. CA22I already asks each prefix whether it can win, and counted 0 for a "yes".

**The new interval is never worse than either of the two landed ones,** at CA22I's price:

| | CA23F, one question per stopped block | CA22I, one per paid prefix | **Here** |
| --- | --- | --- | --- |
| Lower number of a stopped block that can win | w | 0 | **h · w** |
| Upper number | All rows of the block | Rows of the h prefixes | Rows of the h prefixes |
| Solver starts for p paid units | 1 | 2^p | 2^p, the same ones |

**No question is added.** The walk is CA22I's, with one number more at each end (`same-walk`). In compiled code the entries of the solver are equal, and the times don't differ measurably.

**The lower number never falls as fuel grows, and meets the upper one when the search is done.**

## 2. How it works

`walk` runs CA22I's `checked` for each block and adds the block's w to each end. The sum then takes for each end:

| End of the bounded search | Lower number | Upper number (CA22I) |
| --- | --- | --- |
| A solution | Its assignments | The same |
| A failure | 0 | 0 |
| A stopped prefix, the solver says "yes" | **w** | All its assignments |
| A stopped prefix, the solver says "no" | 0 | 0 |
| A stopped split | 0 | All its assignments |

CA22I marks a stopped split "yes" without asking. So the walk gives such an end no w, and it can't be mistaken for a prefix that was found to win.

| Module | Content |
| --- | --- |
| `Prefixes` | The part that runs: `walk`, `lower`, `upper`, `feasible-prefixes`, `estimated`. No proof |
| `Trees` | Sums over the ends of a tree, where a "yes" is right about the rows below it |
| `Exact` | The theorems for plans |
| `Against` | The comparison with CA23F |
| `Controls` | Closed cases, and wrong accounts |
| `Program` | What the compiled comparison prints. Not in the verified core |

## 3. What is proved

For all plans, fuel and earlier decisions, without a condition on the request:

| Statement | Name |
| --- | --- |
| The ends and answers of the walk are CA22I's | `same-walk` |
| The upper number is CA22I's, the status is the search's | `same-upper`, `same-state` |
| A block's lower number is CA22I's plus h · w | `block-lower` |
| **A block whose draws aren't all paid: exactly h · w** | `stopped-lower` |
| **More fuel never lowers the lower number** | `rises`, `rises-by` |

If the request names the plan's open keys:

| Statement | Name |
| --- | --- |
| **The final number lies between the bounds** | `sound` |
| **More fuel never widens them** | `refines`, `refines-by` |
| Once the search is exhausted both are the final number | `settles` |
| Bounds that meet are the final number, also at a cut | `known` |
| **They lie inside CA23F's interval** | `sharper` |

`sound` follows from the two sides of the brief together: the lower number only rises, and at the plan's height it is the final one. `final` is CA22I's table of all assignments, without fuel or search. `refines` goes through the last unit, where stopped prefixes turn into solutions: a prefix that can win becomes at least one solution, which stands for w assignments.

## 4. Controls

Each row lists 0, 1 and 2 units. All blocks draw x, y; h is in brackets.

| Request | Guards | Here | Final | Name |
| --- | --- | --- | ---: | --- |
| x, y | **x = y** | 1 to 4 (1), **2 to 4 (2)**, 2 to 2 | 2 | `equal` |
| x, y | x is true | 1 to 4 (1), 1 to 2 (1), 2 to 2 | 2 | `required` |
| x, y | x and y are true | 1 to 4 (1), 1 to 2 (1), 1 to 1 | 1 | `required` |
| x, y | None | 1 to 4 (1), 2 to 4 (2), 4 to 4 | 4 | `free-or-none` |
| x, y | **A contradiction** | 0 to 0 each time | 0 | `free-or-none` |
| x, y, z | x = y | 2 to 8 (1), 4 to 8 (2), 4 to 4 | 4 | `outside` |
| x, y, z; x was decided | x = y | 2 to 4 (1), 2 to 2, 2 to 2 | 2 | `preset` |
| x, y, z; x was decided false | x is true | 0 to 0 each time | 0 | `preset` |

For x = y with one unit, CA23F says 1 to 4 and CA22I 0 to 4 (`equal`). With x required, the prefix where x is false is impossible and isn't counted.

**Repeated keys:** a block that draws x, x, y has two prefixes after one unit, not four (`repeated`). The unit pays for the key, and not for its place.

**Plans:** a split on z over the blocks "x = y" and "x is true" gives 0 to 8, 2 to 8, 3 to 6 and 4 to 4 at 0 to 3 units, where CA23F gives 0 to 8, 2 to 8, 2 to 8 and 4 to 4 (`up-to-the-end`). `mixture` ends at 3.

**The negative control:** a split on y over two blocks that want x, with only x requested. Both sides count the one assignment, so the lower number is 2 and the final one is 1. The request doesn't cover the plan (`unrequested`). With y requested, 2 is right (`as-requested`).

| Wrong account | Refused file |
| --- | --- |
| Every stopped prefix counts, whatever the solver says | `PrefixesUntested`: 1, not 2 |
| The prefixes count without w | `OutsideForgotten`: 4, not 2 |
| The request may leave out the key of a split | `SplitUnrequested`: 2, not 1 |
| The "yes" of a stopped split counts | `StoppedSplitCounted`: 0, not 2 |

Each has an accepted twin. I also put six faults into copies of `Prefixes`: a weight for a stopped split, a "no" counted, a failure counted, one for each solution, w without the earlier decisions, and one side of a split left out. Agda refuses the proofs for each.

## 5. Compiled

[`agda/ca25e/run.py`](../../agda/ca25e/run.py) compares the program with an account in Python that tries every way to go on from every prefix. **23,856 requests agree** in the interval, the status, h, and CA22I's own interval. Fuel stops 5,208 of them:

| Among the stopped requests | Number |
| --- | ---: |
| The lower number is above CA22I's | 2,264 |
| It is above CA23F's | 516 |
| The upper number is below CA23F's | 297 |
| Both numbers are equal already, because no prefix can win | 1,327 |

The upper number is the review's h · 2^(d − p) · w for each block, with d open keys drawn and p of them paid. This form is tested here and not proved. One unit more never gives a wider interval in any request. Counting every stopped prefix is above the final number in 1,532 requests, so the comparison would notice it.

**What one request enters,** by GHC's own counting, for one block of 12 requested keys. CA22I's entries are the same in each row.

| Guards | Units paid | Interval | h | Starts, here and CA22I | Steps along the store, here and CA22I |
| --- | ---: | --- | ---: | ---: | ---: |
| None | 4 | 16 to 4,096 | 16 | 16 | 672 |
| | 11 | 2,048 to 4,096 | 2,048 | 2,048 | 157,696 |
| All keys equal | 4 | 2 to 512 | 2 | 16 | 1,108 |
| | 11 | 2 to 4 | 2 | 2,048 | 210,894 |
| The first four are true | 4 | 1 to 256 | 1 | 16 | 1,062 |
| | 11 | 128 to 256 | 128 | 2,048 | 207,616 |

With all 12 units paid no question is asked.

**Times** in milliseconds for five equal requests in one new process: median (least to most) of seven rounds after a warm-up. A process without a request takes 3.75 (3.65 to 3.91).

| Guards | Units paid | Here | CA22I alone | Allocated: here, CA22I |
| --- | ---: | ---: | ---: | ---: |
| None | 4 | 5.60 (5.45 to 6.06) | 5.73 (5.30 to 6.03) | 2.6 MB, 2.5 MB |
|  | 8 | 24.18 (23.30 to 24.79) | 24.13 (23.71 to 24.68) | 57.7 MB, 57.4 MB |
|  | 11 | 186.39 (182.89 to 187.45) | 187.23 (184.13 to 200.65) | 572.9 MB, 570.0 MB |
|  | 12 | 175.83 (172.93 to 180.21) | 172.21 (171.17 to 174.55) | 119.5 MB, 110.9 MB |
| All keys equal | 4 | 6.37 (5.59 to 6.70) | 6.18 (5.47 to 6.42) | 3.4 MB, 3.4 MB |
|  | 8 | 23.75 (23.38 to 24.73) | 23.50 (23.27 to 24.31) | 65.7 MB, 65.4 MB |
|  | 11 | 182.20 (179.39 to 182.74) | 179.86 (176.19 to 183.38) | 639.1 MB, 636.5 MB |
|  | 12 | 51.80 (51.31 to 52.90) | 51.37 (50.46 to 51.89) | 77.8 MB, 69.1 MB |
| The first four are true | 4 | 5.65 (5.33 to 5.83) | 5.67 (5.51 to 6.08) | 2.7 MB, 2.6 MB |
|  | 8 | 22.37 (21.91 to 23.50) | 22.38 (22.06 to 23.12) | 59.6 MB, 59.3 MB |
|  | 11 | 173.97 (172.64 to 176.08) | 171.38 (169.99 to 179.51) | 591.9 MB, 589.3 MB |
|  | 12 | 61.53 (59.71 to 97.33) | 59.22 (56.90 to 59.85) | 80.3 MB, 71.6 MB |

The medians of the table differ by at most 4%, and at a cut the ranges overlap in every row. The second number costs under 1.5% more allocation in the rows with a cut, and 8 to 13% more when all is paid. The live data stays below 5 MB (`times.txt`, all rounds in `raw.csv`). Four processors, my other check held while the times were taken, and a load of 1.12 before the start.

## 6. Limits

- **The request must name the open keys of the plan,** as in CA22I and CA23F. Otherwise the lower number can be too high.
- **The price is 2^p solver starts for p paid units.** Where only a lower number above 0 is wanted, CA23F's single question gives w.
- A prefix that can win counts w and no more, also where many of its rows win. It has at least 2 · w rows, so the two numbers of a stopped block meet only where no prefix can win.
- A stopped split adds 0. Its sides aren't looked at.
- The numbers say nothing about which rows win, and don't end the search. The status stays separate.

**Recommendation:** wherever CA22I's interval is computed, return this lower number with it, since the answers are already paid for. It doesn't change the choice between a question per block and a question per prefix. Nothing is changed in the shared code.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=a5558f9c4fc1f028983c2952829f9404ea8a0f84 agda/scripts/check.sh` | Passed, all eight parts, in about 80 minutes beside other whole checks. The four refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca25e/roots.txt)` | Passed. The five modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca25e/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the entries. **Measured:** the times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.
