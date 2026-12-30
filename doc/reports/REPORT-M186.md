# Report M186: what each alternative of a query with choices spends

Brief: `doc/TASK-LEAN-AFTER-1379.md`, M186. Base 792233c3. Rules fixed before the run: `scripts/m186/PROTOCOL.md`, with what changed later. Every record is in `scripts/m186/data`, and `measure.py tables` reads it; its output is `scripts/m186/summary.txt`.
No command, limit or default changes in this step.
After the measurement the private copy was adapted to PR 1481, which gives both kinds of request one type. The policies and the records are unchanged.

## Result

`#logic_neg_find` gives its fast way a quarter of the heartbeat limit, and each alternative of a query with choices an equal part of that.

- **At the default limit of 200,000 the equal parts cost no answer** in 95 requests, with two, four or eight alternatives and one of them slow or all of them. The place of the slow one doesn't matter there.
- **An equal part doesn't protect the others, since a search can't be stopped.** A slow search uses what it uses, up to 11,510 thousand heartbeats, whatever its part. The part only decides whether what it *found* is still checked. So at a half and a
  quarter of the limit, points that had been found were dropped while the fast way had heartbeats left.
- **One other policy, `remaining`, keeps them**: an alternative may use all that is left of the fast way, and never less than its equal part. It answers 15 more of 570 requests with their limits, loses none, and changes nothing at the default limit.
- No reply is wrong. The private copy with the command's policy gives the command's text in all 570 cases.

## 1. The accounts

`M186Shares.respond` is a private copy that notes every alternative, each check and the table: what it was allowed, what it used, the time, and what the kernel used of its own count. In thousands of heartbeats, with the command's policy:

| limit | fast way | alternatives over their part | by up to | all alternatives, most | found, but not checked | left for the table, least |
| --- | --- | --- | --- | --- | --- | --- |
| none | none | 0 of 350 | | 92,070 | 0 | |
| 200,000 | 50,000 | 14 of 350 | 5,260 | 92,070 | 0 | 104,514 |
| 100,000 | 25,000 | 56 of 393 | 8,385 | 92,070 | 18 | 4,514 |
| 50,000 | 12,500 | 87 of 406 | 9,947 | 92,070 | 32 | 0 |
| 20,000 | 5,000 | 103 of 409 | 10,885 | 92,070 | 37 | 0 |
| 10,000 | 2,500 | 57 of 255 | 9,981 | 35,945 | 35 | 0 |

- **Most alternatives cost next to nothing**: 0.8 thousand at the median. Only slow searches exceed a part.
- **What a search uses beyond its part comes from the table's share.** Eight slow searches (`open_8`) used 92,070 of the 50,000 for the fast way, and the table had 104,514 of its 150,000.
- **The joint check** of "no result" uses at most 32, but it needs something: after eight slow contradictions at 100,000 nothing is left, and evidence against every alternative is thrown away. `remaining` doesn't help there.
- **The kernel** has a count of its own for each check, as large as the fast way's quarter. It used 2,432 of 50,000 at most.

## 2. Place and number

`yes`, `no` and `open` say how the slow search ends. The other alternatives have a result at 4 and none at 6. The answers with the command's policy, for one slow alternative among 2, 4 and 8:

| | at 4 | at 6 |
| --- | --- | --- |
| `yes` | answered from 10,000 up | from 50,000 with two, 100,000 with four, 200,000 with eight, at each place |
| `no` | from 10,000 up, or 20,000 if the slow one is first | from 50,000 up, at each place and number |
| `open` | the same | undecided, also without a limit; the table has no answer either |

- **The place matters only at 10,000**: there the reading of the request uses up the quarter where the slow alternative is first, and the table then stops too.
- **The number of alternatives matters for `yes` only**, because its check needs heartbeats after the search. A contradiction is kept until the joint check, whatever the part was.
- `halts(6)` and `stops(6)` are undecided at each limit, and `halts(5)` and `stops(4)` are answered at each. Their searches stop at limits of their own.

## 3. The other policy

The measurements justify a test: in 37 cases an alternative was cut off by its part while the fast way had heartbeats left. `remaining` gives `max (limit - used) (limit / alternatives)`.

- `equal_le_remaining`: no alternative has less than now.
- `remaining_within`: where no search exceeds what it may use, all alternatives together stay below twice the quarter. So the table keeps at least half of the whole limit. The bound can be reached (`M186Tests`).

| limit | answered now | with `remaining` | gained |
| --- | --- | --- | --- |
| none, and 200,000 | 74 | 74 | |
| 100,000 | 68 | 73 | `yes_8` at each place and in all places, `held5` with eight |
| 50,000 | 61 | 71 | the same, and with four |
| 20,000 | 47 | 47 | |
| 10,000 | 29 | 29 | |

**No reply is lost at any limit.** Seventeen of the slow alternatives (`held`) weren't tried before the run.

## 4. Times

The requests with four alternatives and the tests, one process, nothing else running, medians of three repeats.

| limit | requests | the command | the copy | with `remaining` |
| --- | --- | --- | --- | --- |
| 200,000, those that a search decides | 31 | 22.7 s | 22.1 s | 22.9 s |
| 50,000 | 42 | 111.1 s | 112.2 s | 80.9 s |

At 50,000 ten requests take 0.7 to 5.0 s less, since the result that was found is the reply and the table isn't asked: `yes_4` in each place and in all, and `held0` to `held5`.

**Medians that are more than 100 ms higher with `remaining`**: at 200,000 `no_4_3(6)` 405, `no_4_0(6)` 240 and `yes_4_3(6)` 197 ms; at 50,000 `held14_4_0(6)` 437, `open_4_0(6)` 157, `no_4_0(4)` 149 and `held11_4_0(6)` 115 ms. In each of these both
policies had spent the same, to within 0.1 thousand heartbeats, and did the same work. So this is the machine's noise: single runs of the command differ as much.

## 5. Interruption

`M186Tests.outcomes` sets the interruption at the start of each part: the reading, every search, the check, and the table's round. It always reaches the user, and no reply is made of it. The same test with 20,000 thousand heartbeats used up in the
third alternative shows the difference of the policies in a small query: with equal parts its result is dropped, with `remaining` it is the reply.

## 6. Trust, and what is open

Nothing new is trusted. A policy only says how long a part may go on; every answer is still checked by the kernel on the query. The theorems use at most `propext` and `Quot.sound`.

- **First unmet obligation**: `remaining_within` assumes that no search exceeds what it may use, and searches do. A bound for the real use needs one for the heartbeats of a search, from its own limits.
- A small reserve for the joint check would keep the one kind of answer that `remaining` still drops. Only one policy was to be tested, so this is left as an idea.
- **Whether `#logic_neg_find` should use `remaining` is a question for Tim.** It is one line there, and matters only below the default limit or for slower searches than these.

## Commands

```
lake build Cleap.Tests.M186Tests
cd scripts/m186 && lake build && cd ../..
python3 scripts/m186/measure.py shares DIR     # then time DIR 0 to 2
python3 scripts/m186/measure.py tables scripts/m186/data
```
