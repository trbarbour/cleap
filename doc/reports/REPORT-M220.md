# Report M220: a late check may have up to two equal parts

Brief: `doc/TASK-LEAN-AFTER-1635.md`, M220 (PR 1702). Base: `main` at b89a8f2a82 (#1700). Rules fixed before the run, with what was added later: `scripts/m220/PROTOCOL.md`. Theorems: `Cleap/Bridge/M220Spare.lean`; tests: `Cleap/Tests/M220Tests.lean`; records: `scripts/m220/data`; all tables: `scripts/m220/summary.txt`.

## Result

**The answers that step M197A's rule loses can all be had back, without losing any other.** When `#logic_neg_find` finds a result late, its check has one equal part of the fast way's heartbeats. Here it may have up to two. In 3,287 pairs of a request and a limit around the lost answers and on a fine grid, that gives 473 more answers than the command's rule and loses none. Seven answers of the table that the command's rule loses there are
back. 222 ordinary requests at step M197's six limits give 13 more and lose none. No reply is wrong.

**Nothing changes at 50,000 thousand heartbeats or more**, so not at the default of 200,000 either. Most of the gain is below 17,000.

**Recommendation: take the rule into the command.** That is for Tim to decide. The price is proved: where a check is stopped all the same, the table has up to one equal part less, a 32nd of the whole limit with eight alternatives.

## 1. The rule

A smaller part was not tried. It would make a stopped check cheaper, but it loses answers that checks give today (`less_misses`), which the brief excludes. What a stopped check used is lost to the table with any rule (`failed_costs`). So no rule avoids both losses without knowing what the check needs, and the only direction left is up.

`M220Spare.spare`: as the command's, all that is left of the fast way and one equal part at least; and up to **two** equal parts, if every alternative that comes after can still have both of its parts, for its search and for a check, within three quarters of the whole limit. What searches were over isn't counted against that, since no rule bounds it.

With four alternatives, where the searches use all they may: the first failing check may have two parts, and the next ones have one. The last one has two if the ones before it left enough.

## 2. Theorems

- `accepts_mono`: **where the command's rule accepts a check, this one accepts that or an earlier one.** So an answer can only be lost if it is the table's.
- `ran_spare`: **the spending inequality**. If all checks fail, the fast way uses at most one equal part more for each found result than with the command's rule. It is reached (`M220Tests`). With `M212Fall.share_le_left`, that is two parts more than with no part at all (`spare_le_left`).
- `three_quarters`: with nothing over, one round leaves the table a quarter of the whole limit, as with the command's rule. It is reached by two failing checks. A query that is read twice has two rounds, and then only `ran_spare` holds.
- First unmet obligation: these are about a model of the rounds, `M220Spare.Step`, and not about the program. That the program spends as the model does is measured (section 3).

## 3. Answers won and lost

Won and lost are pairs of a request and a limit. "Without a part" is the rule before step M197A.

| Requests | Pairs | Without a part | The command's | This rule | Won against the command's | Lost against either |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Around four lost answers, every 100 | 58 | 43 | 27 | 58 | 31 | 0 |
| Step M212's 37, grid of 39 limits | 1,443 | 811 | 1,052 | 1,211 | 159 | 0 |
| 30 held out, the same grid | 1,170 | 803 | 960 | 1,010 | 50 | 0 |
| 28 more held out, 22 limits | 616 | 150 | 262 | 495 | 233 | 0 |
| The first 37 and 30, six limits | 402 | 289 | 323 | 342 | 19 | 0 |
| 222 ordinary ones, six limits | 1,332 | not run | 1,016 | 1,029 | 13 | 0 |

- **The ranges of step M212 are closed.** In them the command's rule loses what the table had: 8,300 to 8,500, 11,000 to 11,200, 14,100 to 14,500 and 17,400 to 17,800. Here the check answers in all of them.
- The command's rule loses four more answers in the second held out set, and this rule has them too.
- **Half of the first held out set tries nothing.** The command searches at most eight alternatives, and 15 of the 30 requests have 12 or 16. The second set was added in their place after that was seen. The rule wasn't changed.
- A check that is stopped all the same costs the table 3.1% of the whole limit more than with the command's rule in the middle of the runs where that happens, and 3.7% at most.
- No run goes more than 8 thousand heartbeats beyond `ran_spare`, which is what two runs of one request differ by. In the six limits' runs the copy of the command's rule has the command's own text every time.

**A loss is possible, and was not found.** It needs a check that two parts aren't enough for, at a limit where the table answers. With eight alternatives the table then has to answer at a limit below 16 times what the check needs, and below 32 times for the command's rule. The nearest here is `competing_held0_held5`, with 17. The next ones have 21 and more.

## 4. Both readings and interruptions

- The second reading (step M202A) is a round of its own, and its check is under the same rule. `second_held0_named` and `second_held3_named` win nine limits.
- An interruption reaches the user from the search, from the check and from its second part. Heartbeats used up there end in one message with both reasons (`M220Tests`).

## 5. Times

One process, medians. The machine wasn't steady at first: two series of the same rule differed by up to 1.2 s for one request.

- **20,000, 67 requests**: 81.0 s with the command's rule, 79.7 s with the same a second time, 79.3 s with this one. Five requests were 121 to 267 ms slower. Timed again in five alternating pairs, none of the five is. 66 of the 67 have the same reply with both rules, and the same heartbeats.
- **10,000, the 13 requests with another reply**, five alternating pairs: 19.8 s and 15.5 s. Ten are 300 to 980 ms faster. **Two are more than 100 ms slower**: `competing_held0_held3`, 1,905 and 2,066 ms, and `pair_held1_held4`, 2,583 and 2,710 ms. Both have an answer now and had none before: the check goes through, and its kernel part takes the time.

## 6. Found beside it

**On this `main` the command has fewer answers at low limits than on step M212's.** Since step M211A the second reading costs more, 1.47 million heartbeats in place of 0.89 for `second_held0_easy`. So that request has no answer from 6,000 to 8,040, and `second_held3_easy` none from 9,310 to 11,880, where both had one on 31 December. The reading is stopped in its own part, so no rule for the check changes that. Step M217
(PR 1718) has a cheaper second reading. Its owner asked both requests with it and reports the answers back at these limits.

## 7. Limits

- The constructed and the held out requests have expensive alternatives on purpose, so their counts say nothing about how often users meet them. The guards are the same twelve in all sets but the ordinary ones.
- The private copy finds what the pieces were over from its notes of what each part spends. The command has no such notes. Taking the rule over needs a count there, about ten lines in `M178Find.search`.
- Nothing public changes in this step.

## Reproduce

`lake build` in `scripts/m197`, then `scripts/m220/measure.py run` with each set, `time`, `again` and `tables`. `tables scripts/m220/data` reads the records of this report.
