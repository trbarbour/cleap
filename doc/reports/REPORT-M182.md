# Report M182: a second search after a missed division

Brief: `doc/TASK-LEAN-AFTER-1379.md`, M182. Base 792233c3. Rules fixed before the run: `scripts/m182/PROTOCOL.md`, with what changed later. Every record is in `scripts/m182/data`, and `measure.py tables` reads it; its output is `scripts/m182/summary.txt`.
No command, limit or default changes in this step.

## Result

`#logic_neg_find` tries at most 1,000 divisions in a search. If that is what stopped it, **a small second search answers two of three such requests**, and it never costs an answer of the first (`M182Retry.look_keeps`).

- Of 4,500 new random requests with long numbers the search alone leaves 239 open, and 79 with the second search.
- **In the command most of these had an answer already, from the query's table.** Of 555 requests with a second search, 310 answers come from the search instead of the table, and 28 requests that were undecided get an answer. None is lost, and
  no two replies contradict. All 555 take 585 s instead of 1,335 s.
- **In 1,818 recorded requests of earlier steps the second search ran 7 times and changed no answer.** So the gain is for long numbers beside short ones, which clients have rarely shown.
- **No condition for a division of the second round is needed**: dividing a division again brings nothing that one first division doesn't have (`divide_divide`, `deep_ends`).

- In quiet runs, 100 of the new requests with a second search take 82 s instead of 255 s. The 38 that it doesn't answer take 80 ms longer at the median and 0.54 s at most (section 5).

## 1. The division of step M174 can cost the search a point

The command divides each guard by its common divisor before it searches (steps M174 and M170A). That gains far more than it loses: 583 of 3,000 requests with a common divisor, and 15 of the 4,500 mixed ones. But **3 of the 4,500 new requests, and 5
of the 4,500 of seed 1752, had a point before and are open now**, `front:295` among them. The recorded requests of step M174 had shown no loss.

In the command each of these eight still gets its point, from the table. One took 16.8 s for that. The second search brings back all eight, because it has the guards as written.

## 2. The second search

`missed` selects a miss where a division wasn't tried, and where the search ended neither at its limit for steps nor at a table with too long numbers. On step M175's requests, every gain was in this class. `small` gives the second search 500 steps, 300
divisions and 40 facts (first: 2,000, 1,000 and 60), and 1,024 bits in every round. It divides easy facts first (step M175).

The search alone, five settings. `easy` is the first search with easy facts first, and `written` the one without the first division.

| requests | | open now | `written` | `easy` | with a second search | both stopped | lost |
| --- | --- | --- | --- | --- | --- | --- | --- |
| new, mixed (seed 1821) | 4,500 | 239 | 251 | 224 | 79 | 79 of 239 | 0 |
| new, with a common divisor | 3,000 | 0 | 583 | 0 | 0 | none ran | 0 |
| new, step M135's kinds | 1,360 | 416 | 440 | 416 | 410 | 61 of 67 | 0 |
| seen, mixed (seed 1752) | 4,500 | 228 | 239 | 213 | 69 | 68 of 227 | 0 |
| step M155's lost and held ones | 39 | 22 | 23 | 22 | 9 | 9 of 22 | 0 |

- **`easy` in isolation is no replacement**: it gains 16 new ones and loses one.
- `back:293` (step M155) and the 58 guards are answered by the first search, and nothing else is asked.
- Of the 410 that stay open in the third row, 349 weren't selected: they ended at the limit for steps or at a table. `easy` answers none of these either.
- `once` divides in the first round only. **No answer of 13,399 differs from the first search's**, which agrees with section 4. It saves no time either, so it isn't proposed.

## 3. In the command

A private copy of the command (`scripts/m182/Trial.lean`) with either search.

| answer now | with a second search | requests |
| --- | --- | --- |
| the table's | the search's | 310 |
| the table's | the table's | 190 |
| none | the search's | 28 |
| none | none | 87 |

**Does a recovered point change the final answer?** In 28 of 338 cases it is the difference between an answer and none; 16 of the 28 are new requests, and seven are "no result". In the others both give a result, though not always the same one, since the
table and the search may find different points.

**Does the fallback lose a reply?** Not from 10,000 heartbeats up; the default is 200,000. With 67 requests, most of them chosen because the table answers them after a missed division:

| limit | answered now | with a second search | lost | gained |
| --- | --- | --- | --- | --- |
| 1,000 | 7 | 7 | 1 | 1 |
| 2,000 | 34 | 26 | 8 | 0 |
| 5,000 | 57 | 59 | 1 | 3 |
| 10,000 | 59 | 62 | 0 | 3 |
| 20,000 and 50,000 | 62 | 64 | 0 | 2 |

The ten losses are the table's, which then had no heartbeats left. `summary.txt` names them.

## 4. Divisions of the second round

Step M175's `firstBy_ends` says when a division of the first round is certainly made, and left the second round open.

- **`divide_divide`: dividing by `d` and then by `e` is dividing by `d · e`**, also with the rounding.
- `past_side`: a divisor above the largest coefficient says no more than that coefficient does as a divisor. So the one division is always among those that the search considers (`Covers`).
- **`deep_ends`: a contradiction that uses divisions of divisions needs only the first round's budgets for the divisions in their place**, and then the half ends by its second round.

So a sufficient condition for a second-round division is the known one for a single division. `M182Tests.quarter_ends` is a client: no search is run for it. Without the one division `Covers` fails, and with one trial too few the budget test fails (both in the tests).

**First unmet obligation**: later rounds also divide the bounds and sums that were found on the way. Those aren't divisions of guards, and nothing is proved about them.

## 5. Times

One process, nothing else running, medians of three repeats.

| | median | 95% | most |
| --- | --- | --- | --- |
| the search alone now, 306 requests | 14 ms | 96 ms | 365 ms |
| the second search added to it | 12 ms | 59 ms | 95 ms |
| the command now, 100 of them by lot | 392 ms | 18.0 s | 34.4 s |
| the command with a second search | 195 ms | 4.1 s | 6.9 s |

In heartbeats the 100 take 715 million instead of 2,243 million. The 62 that the second search answers take 9 s instead of 187 s, and each is at least 60 ms faster. The other 38 take 72.7 s instead of 68.4 s.

**Slower by more than 100 ms**, all with the same answer as before: `purse` 5, 45, 61, 85, 103, 108, 148, 158 and 216, which stay undecided after 2 to 5 s (0.12 to 0.54 s more, where the same command once more differs by up to 0.51 s), and
`thick:89`, `thick:176`, `front:19`, `front:1072`, `mixed:177`, `back:530` and `back:973`, which the table answers (0.12 to 0.16 s more).

## 6. What is trusted

Nothing new. The second search gives evidence of the first one's kind, and the kernel checks it on the query. The theorems use at most `propext` and `Quot.sound`; core's `Int.ediv_ediv_of_nonneg` uses choice, so `div_div` proves it anew.

## 7. Not measured, and open

- Queries with a choice. Their alternatives have searches and shares of their own (step M186).
- **Whether `#logic_neg_find` should have the second search is a question for Tim.** For: undecided requests get answers and long ones get much shorter, and nothing is lost at the default limit. Against: a second set of limits to explain, for a class of
  requests that recorded clients rarely show.

## Commands

```
lake build Cleap.Tests.M182Tests
cd scripts/m182 && lake build && cd ../..
python3 scripts/m182/measure.py alone DIR      # then command, asked, sweep, under, time DIR 0 to 2
python3 scripts/m182/measure.py tables scripts/m182/data
```
