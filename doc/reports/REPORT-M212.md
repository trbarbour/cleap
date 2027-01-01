# Report M212: a failed check, and the table after it

Brief: `doc/TASK-LEAN-AFTER-1570.md`, M212 (PR 1635). Base: step M197A (PR 1648). Rules fixed before the run: `scripts/m212/PROTOCOL.md`. Theorems: `Cleap/Bridge/M212Fall.lean`; tests: `Cleap/Tests/M212Tests.lean`; records: `scripts/m212/data`; all tables: `scripts/m212/summary.txt`.

## Result

**The control that was missing exists**: a request whose long search finds a result, whose check is then stopped, and which the table settles. **Step M197A's rule can lose such an answer of the table, in a narrow range of limits.** It wins many more: on a grid of 39 limits from 6,000 to 38,310 thousand heartbeats, 37 requests made for this gain 253 answers and lose 3, of 1,443. At step M197's six limits they gain 22 and lose none, and
nothing changes at 100,000 and more. No reply is wrong.

**Recommendation: keep the command's rule.** What it can cost has a proved bound, one equal part of the fast way for each found result, and raising the limit by a few percent brings a lost answer back.

## 1. The control

`after_held3_8_0` is step M186's `held3` with seven easy alternatives that have no result. The search takes 4.0 million heartbeats, the check 0.52 and the table 7.7. An equal part is a thirty-second of the whole limit here.

| Limit, thousand heartbeats | Before | Now |
| --- | --- | --- |
| to about 10,900 | undecided | undecided |
| about 11,000 to 11,200 | the table answers | **undecided**: the check is stopped, and the table has too little left |
| about 11,300 to 16,500 | the table answers | the check is stopped, and the table answers |
| from about 17,000 | the table answers | the check is made; half the time |

The table's numbers are other ones than the search's, and the kernel checks either.

## 2. How often

| Limits | Runs | Won | Lost |
| --- | ---: | ---: | ---: |
| Step M197's six | 222 | 22 | 0 |
| The grid, each 5% above the last | 1,443 | 253 | 3 |

- **Lost**: `after_held0_8_0` at 8,440, `after_held3_8_7` at 14,440 and `competing_held0_held5` at 17,550. Each has an answer again at the next limit of the grid. `after_held3_8_0`'s range falls between two limits of the grid.
- All three have eight alternatives. With fewer, an equal part is larger, and then these checks aren't stopped. **For a loss the check must need more than an equal part, and the table must have had less than that to spare.**
- At the default limit an equal part is 6.2 million with eight alternatives. The dearest check in steps M197 and M212 takes 1.0 million. So a loss there would need a check six times as dear.
- **What a search is over by** is another matter, and no rule for the check changes it: up to 10.8 million in one request here, more than its whole limit.
- **Answers of the table after a failed check**: 17 of 37 at 20,000 before, and 1 now. In the other 16 the check is made.

## 3. Both readings

The private copy (`M197Found`) makes the second reading of step M202A now. `share` has the command's text in all 222 runs at the six limits, and in the three at which an answer was lost.

- An expensive result that only the second reading finds is won as others are: `second_held0_easy` answers from 6,000 in place of 19,350.
- **After the second reading no check failed with the new rule and was followed by an answer of the table.** Two things are in the way. The table doesn't read a name with guards of its own, so it has an answer only through another alternative. And the second reading itself needs up to 1.5 million heartbeats and has an equal part of all alternatives. Where that is enough, the check has an equal part of the new ones only, and these checks need less. `second_held0_held5` at 28,590 shows
  the first step that isn't reached: the reading is stopped, and the table answers through `held0`. So for the second reading the recommendation rests on the theorem, not on a control.
- **Competing results**: `competing_held0_held5` has the only case where the table answers through another alternative after the check of the found one was stopped, from 18,430 to 31,520.
- **A result that only the table finds** stays: `held12_4_0`, `held12_8_2`, and `held0` beside one or two more unknowns, which the search leaves open. No check is made there, so nothing changes.

## 4. Theorems

- `ran_share`: whatever stands between them, all found results together cost the table at most an equal part each, compared with the old rule. The bound is reached (`M212Tests`). In the runs the most beyond it was 8 thousand heartbeats, which is what two runs of one request differ by.
- A failed check cost the table 3.1% of the whole limit in the middle of 247 runs, and 6.3% at most.
- `M186Policy.total_within` (step M197A) held in every run. One came within 69 heartbeats of it.

## 5. Interruptions

At a limit where the check is stopped and the table answers, an interruption reaches the user from the search, the check, and each part of the table. Heartbeats used up there end in one message with both reasons (`M212Tests`).

## 6. Times

One Lean process, nothing else running, medians of three.

| Limit | Requests | Before | Now |
| --- | ---: | ---: | ---: |
| 20,000 | 37 | 51.8 s | 34.4 s |
| 12,500 | 5 | 5.9 s | 3.8 s |

**None is more than 100 ms slower.** The most is 65 ms, `competing_held0_held5`, which pays for a check that is stopped. `yes_4_0` at input 4, which step M197 found 120 ms slower, takes 848 ms in place of 786: the check of the first alternative's result is made now, and before it was dropped and an easier alternative's took its place.

## 7. Limits

- The requests were made to find such cases, so the counts say nothing about how often users meet them.
- Nothing public changes in this step.
