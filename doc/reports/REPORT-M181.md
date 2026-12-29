# Report M181: the quick look before the search of `#logic_neg_find`

Brief: `doc/TASK-LEAN-AFTER-1379.md`, M181. Base: main 792233c3 (#1437). Rules fixed before the run: `scripts/m181/PROTOCOL.md`. Records: `scripts/m181/data`, read by `measure.py tables`; its output is `scripts/m181/summary.txt`.

## Result

**It is safe, and it isn't worth adopting.** Step M173's quick look now hands its solution on, and a private copy of the command, `#m181_find`, checks it on the query as it was written before it searches.
No answer is lost and none is wrong. But the commands take as long as before: 1.004 of the time where there is a result, and 0.990 where there is none, which is inside the noise.

The look does replace the search, in 201 of 281 plain searches with a solution among the old requests. **There is little to save**: those 201 searches take 86 ms together, and the command around each of them takes about 70 to 200 ms.
Step M173's 0.55 of the time was measured on a finder that runs alone.

I recommend no change to the public command, so there is no question for Tim here.

## 1. What was built

- `point` is step M173's look, which now returns the numbers (`point_seen`: it finds something exactly where that one does). `point_sol`: they satisfy the request's own rows, before step M174's division.
- `trying` checks them as the command checks every answer: the kernel confirms the result on the original query. The look and the attempt have a quarter of the fast way's budget for themselves, and none of it is counted against the old search.
- So whatever happens to the attempt, no answer *of the search* can be lost. Only the table, which comes last, can have about a sixteenth of the limit less.
- In a query with choices the look comes before each alternative's own search, so the alternative that is named is the same as before.

`Cleap/Tests/M181Tests.lean` checks each way in which the attempt can end: wrong numbers, too few, out of heartbeats, too deep, interrupted, another error. After the first four the search answers. It also does after a look
that sees nothing and uses up more than the fast way has. The last two are passed on, as today.

## 2. Replies

| requests | | answered now | new | same text | same answer, other numbers | lost | wrong |
| --- | --- | --- | --- | --- | --- | --- | --- |
| steps M170's and M174's | 877 | 832 | 832 | 866 | 11 | 0 | 0 |
| step M178A's, the rest | 48 | 44 | 44 | 48 | 0 | 0 | 0 |
| held out | 114 | 114 | 114 | 88 | 26 | 0 | 0 |
| `missed` | 2 | 2 | 2 | 0 | 2 | 0 | 0 |
| step M143A's recorded ones | 941 | 871 | 871 | 927 | 14 | 0 | not worked out |

"Wrong" is for the held-out ones and `missed`: `held.py` works out both replies' guards and results from their text, without Lean. **All 39 replies with other numbers, and the 14 of the recorded requests, are listed in `summary.txt`.** They are as right as the old ones,
often with smaller numbers, and sometimes the result itself is another one: `under.any` has 9 today and 5 with the look. A client that has recorded a reply would see a change.

All 199 attempts at a plain query were accepted by the kernel, so no fallback was needed there.

`missed` isn't held out. It is the one stream among step M173's inputs where the command's own search ends without an answer although there is one. Today the table answers instead. With the look the table isn't needed, and the reply takes 0.23 s
instead of 0.6 s. Three of the recorded requests, `digits` 5, 17 and 18, are like that too: the command's search stops at a limit and the table answers. Each was asked once, not on a quiet machine: 1.3 million heartbeats instead of 3.1,
0.5 instead of 1.6, and 0.5 instead of 3.3. So there is a gain where the search fails, and it is rare: these three among 941, and none among the other 925 old and 114 held-out requests.

## 3. Times

One Lean process, nothing else running, five turns, each request three times in a turn: now, new, now again, in changing order. Medians in seconds. The ratio is against the mean of the two times now.

| requests | answer | | now | new | now again | ratio |
| --- | --- | --- | --- | --- | --- | --- |
| steps M170's and M174's | a result | 291 | 48.7 | 49.0 | 48.7 | 1.007 |
| | none | 541 | 88.6 | 88.0 | 89.6 | 0.988 |
| step M178A's, the rest | a result | 29 | 5.2 | 5.2 | 5.4 | 0.988 |
| | none | 15 | 2.8 | 2.9 | 2.7 | 1.043 |
| held out | a result | 46 | 10.2 | 10.4 | 10.6 | 0.999 |
| | none | 68 | 11.5 | 11.4 | 11.4 | 0.994 |

The 49 open requests take 24.2 s in both. One request's ratio is 0.99 in the median and 1.2 at 95%. The two times *now* differ by 8 ms in the median, 50 ms at 95% and 630 ms at most. Heartbeats, which don't depend on the machine, are 1.000 and 1.001 of
those now in every row above.

**More than 100 ms slower**: `stops(6)` 2,296 and 2,231 ms now, 2,550 new; `nine(7)` 1,040 and 1,110, 1,243; `ada by a guard`, 7 hours, times 1: 1,204 and 1,105, 1,291; the same, times 4: 1,049 and 1,095, 1,174.
None of them reaches 1.002 of its heartbeats, so I take these for noise. They are named because the rule says so.

The searches alone, summed over the old and held-out requests: 0.43 s where the look sees a solution, 1.28 s where it sees none, and 0.94 s for six that stop at a limit. The looks themselves take 0.26 s. All commands together take 190 s.

**One change after these runs.** The review of the PR found that a look that sees nothing was still counted against the old search, although this report said that it wasn't. The same held for the last check of a query with choices. Now nothing of an
attempt is counted, and the tests have a look that uses up more than the budget, which the earlier version fails. All 1,041 requests were asked once more in all three ways: every text is the one of the five turns, the heartbeats are 1.000 of
theirs in the median, and the times are 0.99 to 1.03 of those now. The five turns above are those of the earlier version. The recorded requests of §2 and all runs of §4 are from the repaired one.

## 4. Less than the usual limit

50 requests, those of `held` and `missed` where the look sees something and the old ones where it sees other numbers, at seven limits from 500,000 to 50 million heartbeats in place of 200 million. **No answer is lost at any of them, and none is gained.**

This is no proof that none can be: a request that only the table answers, and that needs more than 15/16 of the limit, would be lost.

## 5. The rules

| rule | |
| --- | --- |
| R1, no settled answer lost or turned round | holds |
| R2, held-out numbers right | holds |
| R3, at most 1.10 with and without a result | holds, 1.043 at most |
| R4, name what is over 100 ms slower | four named, §3 |
| R5, no answer lost under pressure | holds for the 350 trials |
| R6, worth a proposal | **fails**: no answer more in `held`, and the time with a result is 0.999 there and 1.005 for the old ones, where at most 0.95 was asked for |

The protocol says what was seen before it was written: a trial with 24 old requests, and what the look sees in all old ones. It expected little there. The held-out queries, which are larger, were to show whether that changes. It doesn't.

## 6. What isn't shown

- **First unmet obligation**: a query whose own search is a large part of the command. In `held` the longest search with a solution takes 0.10 s, and the look doesn't see that one. If such queries turn up among users, this can be measured again.
- The requests are the project's and `held.py`'s. No user's queries were recorded.
- `(changing := x)` isn't read by the private command.
- Tried *after* a search that ends without an answer, the look would change no reply of today's search, and it would still spare the table in `missed` and the three `digits`. No answer would be added, since the table has one there, so I didn't
  build it.
