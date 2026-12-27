# Report: step M104 (predicting the finder's work)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-867.md`, M104 (PR 928) · base: main 72e626e4, Lean 4.36.0 · proofs: `Cleap/Bridge/M104Work.lean` · tests: `M104Tests.lean` · measurement: `scripts/m104` · trace: `doc/trace/M104.md`

**The lengths of the numbers make the prediction much better where numbers are long, and not where they are small.** On fresh requests with long numbers, nine of ten predictions are within a factor of 3.4 of the measured time. With entries alone it is 5.5, and with steps alone 25. On small numbers entries alone are as good.

**By the rule that I fixed before timing, lengths aren't worth it in general.** They had to lose at most 5% on small numbers, and they lose 5.4%. A second run of everything gives the same verdicts.

**Two numbers of the table are enough to read:** the denominator and the entry of the step. That costs 0.1 to 0.4% more instructions. Reading the whole table costs 6 to 10%, and helps only in the worst cases.

**No prediction here is good enough for a time limit.** For one run in three with long numbers it is less than half of the true time.

## 1. What is known before a step starts

| | Known | How |
| --- | --- | --- |
| entries of the step | yes, from the shape of the table | read |
| entries of all later steps of a way to a corner | yes, the shape stays | `Fits.pivot` |
| lengths of the step's operands | yes | read |
| a bound for the lengths that the step makes | yes, by step M57's check | step M57 |
| a bound for the work of the step, and of the whole way to the corner | yes, see section 2 | `step_ceiling`, `settle_ceiling` |
| **how many steps there will be** | no, only the allowance | `steps_unknown`: two first tables with the same shape and the same lengths. One takes a step and the other none |
| divisors, sums and the replay after the steps | no | |

## 2. The guaranteed bound

`stepWork` counts the products of 64-bit words that schoolbook arithmetic takes for one step. It is a model of the arithmetic, and no time. With at most `r` equations, `c` columns and `T` digits (`w` words), one step that step M57's check allows takes at most `r · (c + 1) · 3 · w²`. A way to a corner with at most `f` steps takes at most `f` times that, whether it ends in a reply or at the limit.

**The bound is safe and very loose.** On the measured steps it is typically 20 times the counted work for small numbers, and 1,460 times for long ones, because it takes the limit for the length of each number. The least factor was 3.5. Without the check it is wrong (`check_needed`).

**Bound and prediction have different types.** A `Ceiling` carries its proof. A `Guess` has nothing of the kind, and no function turns one into the other. `same_guess` shows why: two tables with the same guess, for any rates, where one step takes 80 times the work of the other.

## 3. The comparison

3,300 training runs and 4,900 fresh ones, step M92's finder, five timings for each. Four of the fresh laws aren't in the training. The numbers are error factors: the median, and the 90th percentile in bold.

| Predictor | Small numbers (2,300) | Long numbers (2,600) | Long rounds (469) | Early refusals (612) | Replays (2,735) |
| --- | --- | --- | --- | --- | --- |
| `S`, steps | 1.5, **4.0** | 2.7, **24.8** | 5.5, **33.9** | 2.3, **3.6** | 1.7, **3.8** |
| `E`, entries | 1.3, **2.0** | 2.9, **5.5** | 1.7, **4.8** | 2.2, **3.4** | 1.7, **4.3** |
| `SE`, both | 1.3, **2.0** | 2.8, **5.5** | 1.7, **5.1** | 2.3, **3.3** | 1.7, **4.1** |
| `G`, and two lengths | 1.3, **2.1** | 1.6, **3.4** | 1.3, **1.8** | 1.6, **2.8** | 1.4, **3.0** |
| `W`, and the longest number | 1.3, **2.2** | 1.6, **3.1** | 1.3, **2.0** | 1.6, **2.8** | 1.4, **2.5** |

- **The gain comes from the lengths**, and not from having one feature more: `SE` is no better than `E`.
- **Long rounds gain most.** There the steps take most of the time.
- **What counts is whether a number is long at all**, 32 digits or more. The fit gives the square of the length no weight for whole requests. For single steps it does.

| Rule, fixed before | First run | Second run |
| --- | --- | --- |
| 1. Lengths are worth it: at most 0.8 times the 90th percentile of `E` and `S` on long numbers, and at most 1.05 times on small ones | **no**: `G` 0.62 and 1.054, `W` 0.56 and 1.07 | **no**: 0.65 and 1.06, 0.55 and 1.08 |
| 2. Two lengths are enough: `G` at most 1.1 times `W` on long numbers | **no**, barely: 1.10 | **no**: 1.19 |
| 3. Cheap: at most 1% more instructions | `S`, `E`, `G` yes, `W` no | the same |

The 99th percentile on long numbers is 24 for `E`, 11 for `G` and 6.4 for `W`. So a look at the whole table does help in the worst cases.

**The charge**, in instructions, on small and on long numbers: steps 0.05% and 0.01%, entries 0.24% and 0.04%, `G` 0.43% and 0.11%, `W` 9.8% and 6.1%. A finder that checks its tables, as step M92's does, looks at all numbers anyway and could hand on the longest one.

**Single steps alone**, 2,821 for training and 4,419 fresh: on small numbers `E` is best (90th percentile 1.6, `G` 1.8). On long ones it is 14 for `E` and 5.4 for `G`.

## 4. Where the rest of the time goes

I looked at this after I had seen the results, so it is a hint and no test.

- **On small numbers the simplex steps are only about a fifth of the time**, 18% in the first run and 24% in the second. With long numbers they are 82%.
- **The rest is mostly the search for cuts.** The six worst predictions of `G` are runs with 1,000 divisors and 8 to 12 steps. With the number of divisors as a feature, the 99th percentile of `G` on long numbers falls from 11 to 5.4, and the 90th on small ones from 2.1 to 1.7.
- The number of divisors is known when a round's cuts begin, and not before its steps.

So an allowance for time should count entries and divisors, and long entries apart. Step M85 proposed entries alone.

## 5. Step M92's report leaves out steps

**When step M92's finder refuses a table while it looks for a bound, its report doesn't count the steps since the last bound.** `unreported` is an example for the kernel: one step made, none reported. In the measurement 123 of the 8,200 runs report too few steps, 464 in all and at most 10 in one run.

No reply is wrong because of it. But the second half gets the allowance that the report says is left, so both halves together can make more steps than the limit says. Step M63's finder, whose report step M85 proved right, has no such exit. If step M92's finder is ever adopted, its halt should carry the steps.

## 6. What this does and doesn't say

- **The rates belong to one machine and one build.** The clock here isn't steady: the five sums for one set range from 7.9 to 12.8 seconds. The medians hide part of that. Between the two runs the rates differ by up to 40%, and in the second run the predictions were too low more often.
- The fit makes relative errors small, which favours predictions that are too low.
- **The guaranteed bound is for the way to a corner**, not for the search for bounds and not for a whole run.
- A comparison of ratios isn't counted, neither in the bound nor in the features.
- The limits of the finder were 64, 256 and 4,096 digits. No other finder was timed.

## 7. Proposal

If a finder is to have an allowance in place of a number of steps, let it count entries and divisors, with a higher rate for entries of steps whose denominator or own entry has 32 digits or more. Don't call it a time limit.

## 8. Commands and checks

`lake build Cleap.Bridge.M104Tests` runs the proofs and tests. `scripts/m104/run.sh DIR` repeats the measurement in about 5 minutes. `scripts/m104/recorded.txt` has both runs. Axioms: at most `propext` and `Quot.sound`.

The protocol was committed before the first run. Three things changed after it. `run.sh` reached my time limit of ten minutes during the last two instruction counts, after all timings, so I made those two by hand, and the counts now run side by side. `evaluate.py` first refused the data because of the missing steps of section 5, and now counts them. The analysis of section 4 was added. The predictors, sets and rules are as they were.

**Run locally**, all with exit code 0, on Lean 4.36.0, on the base 72e626e4: `lake build --wfail` (2,735 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.
