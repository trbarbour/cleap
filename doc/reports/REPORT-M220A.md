# Report M220A: a late check may have up to two equal parts

This puts step M220's rule into `#logic_neg_find`, by Tim's choice "Change the command" of 1 January 2027 (23:40 UTC). Base: `main` with step M217A (PR 1755), the cheaper second reading that Tim chose the same day. Rules fixed before the run: `scripts/m220a/PROTOCOL.md`. Records: `scripts/m220a/data`; tables: `scripts/m220a/summary.txt`.

## Result

When the command finds a result late, the check of it had one equal part of the fast way's heartbeats. It may now have up to two, if every alternative that comes after can still have both of its own within three quarters of the whole limit. On all recorded requests of step M220 **the command has more answers at low limits, loses none and says nothing wrong.** At 50,000 thousand heartbeats or more, so also at the default of 200,000, no
verdict changes.

| Requests | Pairs with a limit | Answers before | Now | Won | Lost |
| --- | ---: | ---: | ---: | ---: | ---: |
| Around four lost answers | 58 | 27 | 58 | 31 | 0 |
| Step M212's 37, grid of 39 limits | 1,443 | 1,066 | 1,237 | 171 | 0 |
| 15 held out, the same grid | 585 | 501 | 551 | 50 | 0 |
| 28 more held out, 22 limits | 616 | 262 | 495 | 233 | 0 |
| 67 at six limits | 402 | 324 | 344 | 20 | 0 |
| 222 ordinary ones, six limits | 1,332 | 1,016 | 1,029 | 13 | 0 |

"Before" is the rule of step M197A with the new second reading, in step M197's private copy.

## 1. What changed

- `M186Policy.late` is the rule, and `M220Spare.spare` is now defined by it. So the theorems of step M220 speak of the command's rule: no answer of a check is lost (`accepts_mono`), and a check that fails costs the table at most one equal part more (`ran_spare`).
- `M178Find.one` gives the check that rule. `M178Find.noteOver` counts what searches, checks and the second reading were over, which the rule leaves out.
- `M186Policy.total_within`, the bound for all that the fast way does, counts a check as two parts. It is reached (`M197Tests`).
- Step M181's private command has the same rule.

## 2. Compared with the study

- Where no second reading is made, every verdict is the one that step M220 recorded for its copy, and every text.
- **With the cheaper second reading more comes back.** Four of step M212's requests gain by it. On the grid they have 26 answers more than in step M220's records, among them all 13 that step M211A had cost at low limits. `second_held0_easy` has its first answer at 6,000 now (8,440 in step M220) and `second_held3_easy` at 8,860 (12,470). For these two the second reading alone does it. `second_held0_named` begins at 6,950 and
  `second_held3_named` at 10,260. They need both changes: with the second reading alone it is 11,310 and 17,550.
- Seven replies have the same verdict in other words, since the second reading ends at another place.

## 3. Times

One process, medians of five alternating pairs, at 10,000: the 13 requests that step M220 timed there take 15.6 s in place of 20.5. Twelve are more than 100 ms faster. **One is 144 ms slower**: `competing_held0_held3`, 1,964 and 2,108 ms. It was undecided and has an answer now, whose check takes the time.

## 4. Limits

- **An answer of the table can still be lost.** With eight alternatives the table has to answer at a limit below 16 times what the check needs. The nearest request known has 17. None of the recorded ones shows a loss.
- Only a query with choices has parts. Nothing changes for any other request.
- Nothing new is trusted. The rule decides only how long a check may take, and the kernel checks what the message says.
