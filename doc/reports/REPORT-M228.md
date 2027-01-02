# Report M228: the longer check can lose an answer of the table

Brief: `doc/TASK-LEAN-AFTER-1702.md`, M228 (PR 1763). Base: `main` at ab819a0238 (#1761). Rules, a prediction and every later change: `scripts/m228/PROTOCOL.md`. Theorems: `Cleap/Bridge/M228Lost.lean`; tests: `Cleap/Tests/M228Tests.lean`; records: `scripts/m228/data`; all tables: `scripts/m228/summary.txt`.

## Result

**Yes, it can.** Since step M220A, `#logic_neg_find` may give a late check up to two equal parts of the fast way's heartbeats. In five of 38 requests built for this, there is a narrow range of limits where the old rule has an answer of the table and the command has none. All ranges lie between 5 and 11 million heartbeats. At the default of 200 million nothing differs.

- A plain model of the costs named the five ranges before any limit near them was run. **All five are real, and none was found elsewhere.**
- A lost answer comes back with a slightly higher limit. The message says that the query is undecided. No reply was wrong.
- In the model of these same requests, the longer check gains answers over nine times as wide a range as it loses (10,280 thousand heartbeats against 1,130, all requests together).

**Recommendation: keep the command's rule.** Step M220 proved that no rule avoids both kinds of loss. So nothing here is for Tim to decide.

## 1. Where the losses are

One alternative of eight has a result, found by a short search. Its guards are k rows over 8 unknowns with small coefficients. The others are easy and have none; p of them come before it.

| Rows k | p | Draw | Check needs (thousand) | Predicted range (thousand) | Lost at | Limit over what the check needs |
| ---: | ---: | ---: | ---: | --- | --- | --- |
| 6 | 1 | 0 | 342 | 4,950 to 5,110 | 4,960, 5,010, 5,030, 5,060 | 14.5 to 14.8 |
| 6 | 1 | 1 | 335 | 5,060 to 5,220 | 5,120, 5,140, 5,170 | 15.3 to 15.4 |
| 12 | 1 | 0 | 483 | 6,560 to 6,750 | 6,620, 6,655, 6,700 | 13.7 to 13.9 |
| 12 | 2 | 0 | 484 | 7,150 to 7,380 | 7,210, 7,265, 7,330 | 14.9 to 15.1 |
| 20 | 0 | 0 | 705 | 10,620 to 10,960 | 10,680, 10,790, 10,910 | 15.1 to 15.5 |

The command itself was run a second time at each of these 16 limits. It loses at 15. The other, 5,060, is the upper end of its range: there the same run may or may not succeed, and both begin to answer for good at 5,065.

**Why earlier steps saw none.** Step M220A's nearest request had 17 times what its check needs. Its guards are few and have large numbers, so the searches and the table cost much beside the check. With many short rows, each row adds 13 thousand heartbeats to the check, 18 to reading the request and 73 to the table. So the limit at which the table answers is soon below 16 times the check.

**The three costs can be set apart.** Rows make the check dearer. An easy alternative before the one with the result costs the table 0.6 to 0.7 million, and the fast way hardly anything. The number of alternatives sets the part. With fewer or more easy alternatives than in the table, and the loss is gone: the table then has enough with both rules, or the check is accepted before the table could answer. With 4 or 6 alternatives (8 requests) there is no loss.

12 requests had nothing to lose: the fast search found no result, or the table had no answer at 30 million. They were run at the default only.

## 2. Theorems

In the model of step M220 (`M220Spare.Step`), with any number of alternatives:

- `lost_band`: at a loss no check is accepted, and what the table needs lies in a band that is at most **one equal part wide** for each found result. The band is reached at both ends (`M228Tests`).
- `lost_part`: some check needs more than one equal part.
- `two_parts`, `lost_two`: if a part of the fast way's limit was still there when the alternative began, its check has two parts for certain. So at a loss the first found result's check needs more than two: with eight alternatives more than a 16th of the whole limit.

**This corrects step M220A's report**, which gave 16 as the bound in every case. Where less than a part was left at the start, a check has between one and two parts, and the bound is 32. The tests have a model example at 31. No request here comes near it: what is used before the check would have to be more than four times what the check needs, and it is 3.2 to 3.6 times here, apart from one request whose search is over its part.

First unmet obligation: as in step M220, the theorems are about the model. That the program spends as the model does is measured.

## 3. The model against the program

344 replies around the transitions, 60 thousand heartbeats to each side: 332 are the model's. The 12 others:

- 4 are of one request, `tight6_0_8_0`, whose search goes over its part by up to 0.7 million. The model counts nothing as over, and the command rightly leaves that out of its rule. So in three of the four the check is accepted where the model said that it has less.
- 4 are requests with 4 or 6 alternatives, 60 below the limit where the model says that the request can be read in time. It was read, and the check accepted. The profile had found a little more for the reading.
- 4 are at the limit where the table begins to answer, which was found to 20 thousand heartbeats only.

At the 16 losses the table had 155 to 341 thousand heartbeats less than with the old rule. That is an equal part each time, within 9 thousand.

No check that the old rule accepts is stopped. At 200,000 all three sides have the same text for all 38, and every request has an answer.

## 4. Times

One process, five alternating pairs, medians in ms: the old rule, the same a second time, the command's.

| Request | Limit | Old | Old again | Now |
| --- | ---: | ---: | ---: | ---: |
| k = 20, p = 0 | 10,790 | 1,690 | 1,716 | 1,207 (no answer) |
| k = 12, p = 1 | 6,655 | 1,017 | 1,002 | 741 (no answer) |
| k = 6, p = 1 | 5,030 | 771 | 777 | 565 (no answer) |
| the same three | 200,000 | 462, 290, 224 | 471, 291, 225 | 461, 293, 222 |

## 5. Interruptions

An interruption during the longer check reaches the user at a limit with a loss too, and the table isn't asked then (`M228Tests`). Heartbeats used up in the check end in a message with both reasons.

## 6. Limits

- **The requests are built to lose, so the counts say nothing about how often a user meets a loss.** The model's ranges for gains and losses are those of these requests only.
- The tested region: 8 unknowns, 6 to 20 rows, 4, 6 or 8 alternatives, one of them with a result, limits from 3 to 30 million and the default. A loss at a much higher limit needs a check that costs a 16th of it, and nothing here excludes that for a much larger query.
- The generator was wrong at first, and the rows were made looser so that the table has an answer at all. Both changes were made after profiles and before any limit near a transition (`PROTOCOL.md`).

## Reproduce

`lake build` in `scripts/m228`, then `scripts/m228/measure.py` with `profile`, `edges`, `edge`, `time` and `tables`. `tables scripts/m228/data` reads the records of this report.
