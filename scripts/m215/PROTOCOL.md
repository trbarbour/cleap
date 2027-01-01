# Step M215: the boundary of the mixed check, fixed before the counted runs

Base: main b89a8f2a, where `#logic_neg_confirm` has step M206's mixed check (**now**). **Before** is `#m203_one`, the command from step M203A to step M206A. Each takes part twice, so each has a control: **before, again** and **now, again**.

**Order.** The four take turns in one process, in a Williams square: in four rounds each comes once in each place, and once right after each other. Eight rounds are two squares. One round before them isn't counted, and is recorded too.

**Difference of a round**: the mean of the two for *now* less the mean of the two for *before*. **Control of a round**: the second *before* less the first.

## 1. The disputed times

From syntax to message, under Lean's ordinary limits, eight rounds each:

- 300 days, right evidence: step M206A had one run, 6.8 s now and 5.6 s before.
- 100 and 110 days, 7 and 10 exams, with the last line wrong: they broke step M206's condition.

And the kernel's check alone, for 300 days and for the same four with right evidence, eight rounds.

**A loss counts as established** if the median difference is over 100 ms and seven or eight of the eight differences are positive. **It counts as absent** if the median difference is at most 100 ms. Otherwise it stays open. Every median over 100 ms is named, in the controls too, and so is the round that isn't counted.

The messages, statement and axioms are compared in the round that isn't counted and in the last one. In the others only whether the evidence is accepted, and the statement: making the text of 300 days takes far longer than the check.

## 2. The switch after line 16

Made requests with 20, 200 and 1,000 rows, and right evidence of 15, 16, 17, 18 and 32 lines, where line `i` repeats a row. Then 20 lines, with the line at position 14, 15, 16 or 17 wrong, counted from 0. The kernel's check alone: heartbeats, and time in eight rounds.

**Expected**: up to 16 lines *now* costs less where there are many rows. From 17 lines on it costs what *before* costs and the 16 lines' lookups, at most 5% more heartbeats with 200 rows and more.

`M215Tests` compares complete answers of the commands for: a right and a wrong line on both sides of the switch; a line after it that uses a line before it, and one that uses line 15 or 16; a line before it that uses one after it; a line that uses itself; rows, lines and unknowns that aren't there, on both sides.

## 3. Limits

- **Heartbeats**: the least limit at which the kernel accepts, to a thousandth, on step M207's 24 requests and 300 days. Where *now* needs more, a request that was accepted could stop. Then days from 40 to 70 are tried at Lean's 200 thousand, for a request that only one of the two accepts.
- **Depth**: a line that adds up 1,021 or 1,022 rows, as the first line and after 17 others. The command accepts all four; the second is accepted by the check in reserve.

Budget: an hour and a half. **No change is proposed from a time alone.**
