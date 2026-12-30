# Report M182A: `#logic_neg_find` searches again after a missed division

This puts step M182's second search into the public command, by Tim's choice of 29 December 2026. Measured on PR 1481 (589e81e0); PR 1491 (step M180A) was merged in afterwards. Rules fixed before the run: `scripts/m182a/PROTOCOL.md`. Records: `scripts/m182a/data`, read by `measure.py tables`; its output is
`scripts/m182a/summary.txt`.

## Result

Of 2,528 requests compared before and now, 32 that were undecided have an answer, **none lost one, and no two answers contradict**. Of the 182 requests about choices, timed quietly, one more is answered, and all take 22.6 s instead of 24.8 s. None is more than 100 ms slower.

## 1. What changed

- **`NegFind.answer` and `M178Find.one` call `M182Retry.look`** in place of `M174Divide.look`. The second search runs only where the first one didn't try a division, and ended neither at its limit for steps nor at a table. It may take 500 steps and
  300 divisions, and gets the guards as written. `look_keeps`: an answer of the first search is never lost or changed.
- **A query with a choice has it for each alternative**, within the part of the heartbeats that the alternative has. Step M182 hadn't measured this, so it is measured here.
- If both searches stop, the message names the limits of the first one, as before.
- Three test queries that were there to be open have no result now, with the guards that say so: `M178Tests.stops` and `halts` at 6, and `M179Tests.stuck` for the value 6. New queries (`stuck`, `stuck3`, `stays`) show an alternative that stays open.
- The guides are unchanged. `scripts/lu8/session.py run` finds all their 100 replies as printed.

## 2. Replies

| requests | | open before | open now | another text |
| --- | --- | --- | --- | --- |
| steps M170 and M174, recorded | 877 | 18 | 18 | 0 |
| step M143A, recorded | 941 | 60 | 60 | 1 |
| step M182's queries | 615 | 115 | 87 | 338 |
| step M186's queries with alternatives | 95 | 23 | 19 | 4 |

- **Step M182's 615 queries**: each text is the one of that step's private copy. In 310 of them the answer was the table's and is the search's now.
- **Step M143A's 941**: `sample|digits:5` has the same value, now from the search and with another witness.
- **Step M186's 95 queries** also at 100,000 and 50,000 heartbeats: four more are answered at each, and none is lost. The four are `stops(6)`, `halts(6)` and `held13` among four and eight alternatives, each "no result".
- Step M182 found that replies are lost at 5,000 heartbeats and less. That holds for the command now.

- **`(changing := x)` for queries with choices** (step M180A): `scripts/m180a/check.py` finds 590 of its 596 lines as recorded. The other six are of `stops` at 4 and 5, where the table was asked before. They say "no result" now, so the line about the input
  comes too. It gives a number that is enough and says that a smaller change is undecided, since the searches behind that line don't have the second search. The script still names these six as different from step M180's record.

## 3. Times

- **Step M179's 182 requests about choices**, medians of three quiet repeats: 24.8 s before, 22.6 s now, 24.7 s before once more. `jam(4)` for the value 8 was open after 2.3 s and is excluded after 0.27 s. No other request differs by more than 100 ms or has another text.
- **Step M186's 95 queries** at the default limit: 3,996 million heartbeats instead of 4,267 million. Where the second search stops too, it adds 1.5 million at most.
- **Plain queries** were timed in step M182: 100 with a second search take 82 s instead of 255 s, and 16 are 0.12 to 0.54 s slower. `REPORT-M182.md`, section 5, names them.

## 4. Trust

Nothing new. The second search is untrusted like the first, and the kernel checks what the message says on the query's own term.
