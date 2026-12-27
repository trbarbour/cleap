# Report: step CA29J (do at least t rows win?)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA29.md` (PR 1148), CA29J · Trace [`doc/trace/CA29J.md`](../trace/CA29J.md) · Base `b19ded70933e805712f383c5b68402905aaaf960` · Sources [`agda/clients/CA29J/`](../../agda/clients/CA29J), [`agda/test/refused/CA29J/`](../../agda/test/refused/CA29J), [`agda/ca29j/`](../../agda/ca29j)

## 1. Answer

**A stopped search can be asked whether at least t rows win, and the looking ends at the first bounds that decide it.** "Yes" is said when the lower bound reaches t, and "no" when the upper bound falls below t. Otherwise the reply has the two bounds. Each reply also has the units that are left and the state from which the question goes on.

**The verdict is right, and it stays.** Further units in any order don't change it. A question in two parts gives exactly the reply of one question with both allowances: the same verdict, units left and state.

**The verdict says nothing about the search.** That one is still cut if its fuel didn't suffice, also after "no".

**Compiled, an early decision saves most of the work:** 9.6 ms instead of 122 for a deep plan. **A question that is decided only at the end costs more** than using all units and comparing once, up to 1.9 times as much here, since the bounds are needed after each unit.

**Recommendation:** use it when the target is far from the likely number. If the exact number is wanted, CA28F's bounds with all units are cheaper. Nothing is changed in the shared code.

## 2. How it works

The state is CA28F's list of pieces: a block that is counted, or a stopped split with its rows. One unit opens one split, which the caller's order chooses. All of this is CA28F's landed code. New is the look at the bounds before each unit:

| Bounds a to b | Reply |
| --- | --- |
| a is t or more | Yes, no further unit |
| b is less than t | No, no further unit |
| a below t, b at least t | Open one more split, or reply a to b if there is no unit |

If b is exactly t, all rows that are left may still win, so nothing is decided. The numbers are compared as machine numbers, since they grow as 2 to the number of open keys.

| Module | Content |
| --- | --- |
| `Ask` | The part that runs. No proof |
| `Exact` | The theorems |
| `Controls` | Closed cases, and what goes wrong |
| `Program` | What the compiled comparison prints. Not in the verified core |

## 3. What is proved

For every plan, target t, order, search fuel and number of units. The request must name the keys that the plan asks for, as in CA25D.

| Statement | Name |
| --- | --- |
| **"Yes" means that t rows or more win, "no" that fewer do.** Without a verdict the final number lies in the bounds, and the target is above the lower and not above the upper one | `right` |
| **A verdict stays** for any number of further units, in any order | `stable` |
| So a further question returns it at once, with all of its units | `no-more-work` |
| **Two parts are one question:** units left by the first part and k more give the whole reply for j + k units | `two-parts`, `resumed` |
| No bounds before the last ones were decisive, and units used + units left = units given | `traced` |
| The reply's bounds are CA28F's for the units used | `traced`, `undecided` |
| Without a verdict no unit is left | `undecided` |
| With a unit for each split that some row reaches there is a verdict | `always` |
| t = 0 is "yes" without a unit, for any pieces | `none-wanted` |
| Each unit used makes one piece more: a counted block, or a closed split | `work`, `account-of` |
| The status is the search's | `same-status` |

For `two-parts` the order and the target must be the same in both parts. For another order the verdict is still right by `right` and `stable`, but the units used may differ.

The brief asks for the unused units with an undecided reply. By `undecided` there are never any.

## 4. Controls

CA28F's plan `deep` has 7 winners of 8 rows. Its bounds after 0 to 3 units are 0 to 8, 4 to 8, 6 to 8 and 7 to 7.

| Question, 9 units | Reply | Units left |
| --- | --- | ---: |
| At least 0 | Yes, also with no unit at all | 9 |
| At least 1, or 4 | Yes | 8 |
| At least 5 | Yes | 7 |
| At least 7 | Yes | 6 |
| At least 8, which is all rows | No | 6 |
| At least 9 | No | 9 |

**With t = 8 the upper bound is the target** after 0, 1 and 2 units, and there is no verdict (`at-the-top`). **Two contradictory blocks:** one unit gives "no" for t = 1, and the search is still cut (`still-cut`). Two units and then four give the reply of six (`resumes`).

| Wrong account | Refused file |
| --- | --- |
| "No" as soon as the upper bound is the target | `TopIsMissed`: all 8 rows win |
| The second part begins with the whole plan again | `StateForgotten`: 4 winners are known, not 7 |
| A verdict ends the search | `DecisionEndsSearch` |
| A decided question uses up its units | `AllUnitsSpent`: 8 are left |

Each has an accepted twin. I also put eight faults into copies of `Ask`: both comparisons off by one, units lost at a decision, units not used up, a unit used before the first look, the first part's units forgotten, no unit used at all, and a status with other fuel. Agda refuses each.

## 5. Compiled

[`agda/ca29j/run.py`](../../agda/ca29j/run.py) compares the program with an account in Python that tries every assignment and finds the bounds for each number of units from the plan anew. **4,184 questions agree,** in one part and in two, in both of CA28F's orders. The reply is "yes" for 2,066, "no" for 1,828, and 290 stay undecided. In 1,239 the verdict comes although the search is cut, in 690 with a split still closed, and in 156 only in the second part. In 49 the upper bound is the target and nothing is decided. Every verdict is compared with the final number too. A second part that begins again gives another verdict or other bounds in 275.

**What one question enters,** by GHC's own counting, with units for all splits:

| Plan and target | Starts of the solver: with the question, with all units | Splits opened | Bounds added |
| --- | --- | --- | --- |
| 255 splits, t = 1 | **2**, 256 | 8, 255 | 45, 256 |
| 255 splits, 128 of the 256 winners | **128**, 256 | 128, 255 | 8,385, 256 |
| 255 splits, all 256 winners | 256, 256 | 255, 255 | 32,896, 256 |
| 64 deep splits, a quarter of the rows | **1**, 65 | 1, 64 | 3, 65 |
| 64 deep splits, all winners | 65, 65 | 64, 64 | 2,145, 65 |

In two parts the solver starts and opened splits are the same. The bounds are added up once more, at the start of the second part.

**Times** in milliseconds for five equal requests in one new process: median (least to most) of seven rounds after a warm-up, the order mixed. A process without a request takes 4.18 (3.94 to 4.60).

| Plan | Target | With the question | In two parts | All units, one comparison |
| --- | --- | ---: | ---: | ---: |
| Full plan of 255 splits | 0 | 7.76 (7.17 to 8.29) | 7.66 (7.55 to 8.05) | 14.93 (13.96 to 16.01) |
| Full plan of 255 splits | 1 | 8.08 (7.62 to 8.67) | 8.27 (7.77 to 11.87) | 14.28 (13.43 to 14.65) |
| Full plan of 255 splits | 128 of 256 | 13.23 (12.98 to 13.59) | 13.59 (13.00 to 14.07) | 14.64 (13.87 to 15.46) |
| Full plan of 255 splits | 256 of 256 | 21.96 (21.28 to 28.36) | 22.83 (20.91 to 24.28) | 15.15 (14.17 to 17.06) |
| Full plan of 255 splits | 257, one more than win | 22.37 (21.67 to 24.58) | 22.76 (21.67 to 23.87) | 15.00 (13.74 to 17.59) |
| Full plan of 255 splits | 512, all rows | 7.99 (7.75 to 9.03) | 7.89 (7.50 to 9.91) | 14.63 (14.03 to 15.62) |
| Deep plan of 64 splits | A quarter of the rows | 9.60 (9.16 to 10.09) | Not timed | 121.70 (120.93 to 123.81) |
| Deep plan of 64 splits | 2^64 | 229.32 (224.88 to 235.76) | Not timed | 122.22 (120.90 to 126.26) |
| Deep plan of 64 splits | 2^64 + 2, one more than win | 226.55 (225.48 to 230.94) | Not timed | 122.04 (121.19 to 123.04) |
| Deep plan of 64 splits | All rows | 11.37 (10.91 to 20.10) | Not timed | 121.88 (120.45 to 124.58) |

**The price of looking often.** After each unit the bounds of all pieces are added again. This is quadratic in the units, and it needs the number of rows of each closed split, which a lazy program doesn't compute if only the last bounds are read. Keeping the sum and changing it by the opened piece would save the additions and not the numbers of rows. I didn't build that.

**Memory.** For early decisions the question allocates 8.4 MB against 23.6 MB in the full plan, and for late ones 40.3 MB. The live data that a collection saw is under 0.33 MB for all. This is what GHC's `-t` reports. All rows are in `times.txt`, all rounds in `raw.csv`. Four processors, with my other jobs paused during the timing.

## 6. Limits

- A unit is one split and at most two solver starts, as in CA28F. It isn't a fixed amount of work.
- The verdict is about rows of the request's keys that win, not about answers that the search has shown.
- The state must be kept with its request: the types don't tie them together.
- `right` needs a request that names the plan's open keys. `two-parts`, `traced` and `work` don't.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=b19ded70933e805712f383c5b68402905aaaf960 agda/scripts/check.sh` | Passed, all eleven parts, in one tree with the files of CA29C and CA29F, which share nothing with these. The parts were run separately on one machine |
| `agda/caf2/run.sh roots $(cat agda/ca29j/roots.txt)` | Passed. The three modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca29j/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the entries. **Measured:** the times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.
