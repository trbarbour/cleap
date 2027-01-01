# Report M215: the boundary of the mixed check

Task: `doc/TASK-LEAN-AFTER-1635.md`, M215. Base: main b89a8f2a, where `#logic_neg_confirm` has step [M206A](REPORT-M206A.md)'s mixed check. A study: nothing in the library changes. Tests: `Cleap/Tests/M215Tests.lean`. Trace: `doc/trace/M215.md`. Rules, programs and data: `scripts/m215`.

*Now* is the public command. *Before* is `#m203_one`, the command from step M203A to step M206A.

## 1. Result

- **The times that step M206 left open are no established losses.** Three of its four misses and 300 days are within 86 ms of before over eight rounds. The fourth, 10 exams with the last line wrong, stays open from syntax to message: the median is 219 ms slower, and the command before differs from itself by up to 1.4 s there. The kernel's check alone, where the two differ, takes 39 ms more of 1.4 s.
- **The switch decides nothing.** Wrong lines, references across it and references that can't be used give the same words, theorem and axioms on both sides.
- **It has a small price**: evidence of exactly 16 lines costs 2 to 6% more objects than before, since the trees are made though no line needs them. I had expected a gain there.
- **Heartbeats**: the kernel needs up to 6,625 more than before, out of Lean's ordinary limit of 200 million. In the largest request it needs 6,000 less. Only a limit set that closely by hand can tell the two apart.
- **Depth is as before**: 1,021 rows in one line pass, and with 1,022 the check in reserve accepts, before the switch and after it.

**Recommendation: no change.**

## 2. The disputed times

Eight rounds under Lean's ordinary limits. Each check takes part twice, in an order where each comes equally often in each place. The difference is *now* less *before*, in milliseconds. The control is *before* less itself.

| From syntax to message | Before | Now | Median difference | Slower rounds | Control, median and range | First round |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 300 days, right | 4,515 | 4,712 | +86 | 5 of 8 | +252 (-403 to +2,702) | -166 |
| 100 days, last line wrong | 3,104 | 3,147 | +20 | 5 of 8 | -83 (-159 to +44) | +16 |
| 110 days, last line wrong | 3,463 | 3,447 | +5 | 4 of 8 | -20 (-259 to +783) | +7 |
| 7 exams, last line wrong | 1,983 | 2,012 | +18 | 6 of 8 | +42 (-107 to +173) | +43 |
| **10 exams, last line wrong** | 8,118 | 8,118 | **+219** | 5 of 8 | -92 (-1,353 to +1,383) | **+231** |

By the rule fixed before, a loss is established with a median over 100 ms and seven of eight rounds slower. 10 exams has the first and not the second, so **it is open**. 300 days counts as no loss, but its scatter is as large, so the kernel's check alone says more:

| The kernel's check alone | Before | Now | Median difference | Slower rounds | Objects, now to before |
| --- | ---: | ---: | ---: | ---: | ---: |
| 300 days, right | 2,995 | 2,866 | -117 | 0 of 8 | 0.999 |
| 10 exams, right | 1,354 | 1,394 | +56 | 6 of 8 | 1.001 |
| 10 exams, last line wrong | 1,431 | 1,472 | +39 | 7 of 8 | 1.003 |
| 7 exams, last line wrong | 327 | 343 | +14 | 8 of 8 | 1.014 |

100 and 110 days differ by at most 13 ms, right or wrong. **The runs with the last line wrong were added after the first results**, for the open request. What a command does after the kernel's refusal, finding the reason, is the same code for both.

Single rounds over 100 ms slower are listed in `scripts/m215/data/summary.md`, each with its control: 14 of 135 in the three sets of this section, the first rounds included, and 2 of 243 in section 3. The largest is +670 ms, for 300 days.

## 3. The switch after line 16

Made requests whose lines each repeat a row. Objects that the kernel makes, now to before:

| | 20 rows | 200 rows | 1,000 rows |
| --- | ---: | ---: | ---: |
| 15 lines, right | 0.963 | 0.987 | 0.975 |
| **16 lines, right** | **1.057** | **1.044** | **1.023** |
| 17 lines, right | 1.055 | 1.028 | 1.005 |
| 32 lines, right | 1.075 | 1.026 | 1.005 |
| line 15 of 20 wrong | 0.934 | 0.563 | 0.121 |
| line 16 of 20 wrong | 1.063 | 1.030 | 1.006 |

Lines are counted from 0, so line 15 is the last before the switch. With 1,000 rows a wrong line 15 is refused in 87 ms and a wrong line 16 in 648, where both took about 670 before.

- **Held**: from 17 lines on, at most 5% more objects with 200 rows and more. The time is at most 20 ms more in the median.
- **Failed**: that up to 16 lines cost less. 15 do. With 16 lines the trees are made for an empty rest. A test for that would save 15 ms with 200 rows and up to 53 with 1,000. I don't propose it, because few requests have exactly 16 lines, and each proof about the check would have one more case.
- The first rounds with 1,000 rows and 16 lines were 110 ms slower, and the median is +53.

`M215Tests` compares message, statement and axioms of four commands, the public one and three others, for:

| Evidence | Answer, the same everywhere |
| --- | --- |
| 15 to 18 lines, with a right end, with none, and with an end beyond the last line | accepted; refused, with the reason |
| line 14, 15, 16 or 17 wrong; 15 and 16 wrong | refused, naming the first |
| lines after the switch that use lines before it, after it, both, and early rows | accepted |
| at line 15 and at line 16: row 40 or 5,000, which aren't there, the line itself, a later line across the switch, line 99, an unknown that isn't there, a division by zero, a negative multiplier | refused, with the reason |

## 4. Limits

**Heartbeats.** The least limit at which the kernel accepts, to a thousandth, on step M207's 24 requests and 300 days. *Now* needs 1.001 to 1.080 of before in the 24, and 0.998 for 300 days. The difference is at most 6,625 heartbeats. Lean's ordinary limit is 200 million, and 300 days need 2.5 million. Each least limit was found twice and was the same.

I had planned 31 requests of 40 to 70 days to straddle Lean's ordinary limit. **That was a mistake of a factor of a thousand**: they need about a thousandth of it, and both checks accept all 31.

**Depth.**

| One line that adds up | as the first line | after 17 others |
| --- | --- | --- |
| 1,021 rows | accepted by the mixed check | accepted by the mixed check |
| 1,022 rows | accepted by the check in reserve | accepted by the check in reserve |

If such a long line is wrong, all commands say that the evidence is refused and that the reason can't be read.

## 5. First unmet obligation

From syntax to message, 10 exams with the last line wrong take 8.1 s, of which the kernel's check is 1.5 s. Right evidence of this size took 2.5 s in all in step M207. So finding the reason of a refusal takes more than the check, for long evidence. I haven't measured its parts.

## Commands

```
lake build Cleap.Tests.M215Tests
LAKE_ARTIFACT_CACHE=false scripts/m215/run.sh DIR    # about 70 minutes, on a machine that does nothing else
python3 -B scripts/m215/tables.py scripts/m215/data  # the tables, from the recorded runs
```
