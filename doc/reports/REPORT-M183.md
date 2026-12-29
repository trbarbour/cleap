# Report: step M183 (a second change under a first one, where the query names its sums)

29 December 2026 · brief: `doc/TASK-LEAN-AFTER-1379.md`, M183 (PR 1440) · base: main 792233c3, Lean 4.36.0 · theory: `Cleap/Bridge/M183Named.lean` · search: `M183Seek.lean` · queries: `M183Client.lean` · tests: `Cleap/Tests/M183Tests.lean` · measurement: `scripts/m183` · trace: `doc/trace/M183.md`

**Step M172's conditional change works for queries that name their sums.** The user fixes one input, and gets the nearest change of another. 1,966 questions were asked, 1,208 of which step M172's reader can't read. **None of the answers is wrong**, compared with trying every case without Lean. All 510 cases of step M172 get the recorded answers.

- **It is the same as writing the request again** with the first change in it: the same answer and the same line in all 1,966 cases, and that is proved too (`reentered`).
- **The first new value comes first**, in the proved statement (`Given.Means`, step M172's) and in each line: "with each = 3: most: exactly 8 more is enough (14)".
- **No pair is called the best.** In 561 comparisons a larger first change made the second one larger.
- Nothing is offered to users, and no command, message, rule or default changes.

## 1. What is proved

| Statement | What it says |
| --- | --- |
| `given_ok`, `given_reading` | An accepted answer holds about the query's own term, for today's inputs with the first change |
| `reentered` | Any request that reads as today's with the first change in it gets the same answer |
| `either_first` | The rows for a pair of numbers are the same, whichever of the two inputs was opened. A name or an input may be used any number of times |
| `idle_first` | An input whose coefficient is 0 in every guard changes nothing as the first change |

`given?` is step M171's check after the first change, so there is no second notion of a sum with names. The two inputs have to differ, and the first has to be a number.

## 2. The cases of the brief

| Case | Request | Line |
| --- | --- | --- |
| Repeated uses: `each` is in two names, one of them doubled | `twice` 1 6 7 | with each = 3: most: exactly 8 more is enough (14) |
| Two equal numbers, 7 and 7 | `seesaw`, `left` first | with left = 4: no change of right is needed |
| | `seesaw`, `right` first | with right = 4: left: exactly 2 less is enough (5) |
| The same name twice | `right` and `right` | refused: the second input has to be another one |
| The name of a sum, or a wrong name | `sum`, `rihgt` | refused, with the list of the inputs |
| Cancellation, as the first change | `cancels`, extra = 9 | hi: exactly 3 more is enough (7), as with any other number for `extra` |
| Cancellation, as the second change | `cancels`, hi = 6 | extra: no number helps while the other inputs stay as they are |
| Units that can't be combined | `shift`, hours = 7 | money: exactly 15 more is enough (115) |
| | `shift`, money = 120 | hours: exactly 1 less is enough (7) |
| A stopped second search | one bit for each number | undecided, with the reason and no number |

**Hours and money**: one hour less and 15 more, or 20 more and one hour less, both work. The reply answers the question that was asked and adds no hours to money.

**A larger first change may make things worse**: for `crates` at 12, a lid of 1 needs a size 1 larger, and a lid of 4 a size 4 larger.

## 3. The count

The questions and rules were committed before the run (`PROTOCOL.md`).

| Questions | Asked | The first change is enough | One direction | Both | Both, as far | No number helps | Read by step M172 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Step M172's record | 510 | 28 | 243 | 39 | 10 | 190 | 510 |
| Step M171's desk, three forms | 336 | 54 | 153 | 0 | 0 | 129 | 112 |
| 40 random queries, three forms | 640 | 106 | 267 | 1 | 3 | 263 | 96 |
| 10 queries with gaps, three forms | 160 | 13 | 55 | 46 | 0 | 46 | 40 |
| `twice` | 96 | 15 | 39 | 0 | 0 | 42 | 0 |
| `cancels` | 96 | 24 | 54 | 0 | 0 | 18 | 0 |
| `seesaw` | 48 | 13 | 24 | 0 | 0 | 11 | 0 |
| `shift` | 32 | 4 | 28 | 0 | 0 | 0 | 0 |
| `crates` | 48 | 4 | 12 | 2 | 1 | 29 | 0 |

- **Every answer is exact**: a nearest number or "no number helps". None is only a bound and none is undecided.
- **Where step M172's reader works too, it says the same** (758 questions).
- **How a sum is written doesn't matter**: 512 questions in three forms, no difference.
- **Can the judge fail?** Each question also has an answer for another first number. Where the truth is another, all 4,588 such exchanges were noticed.
- **Changed after the run**: the judge tried prices up to 120 only and called seven right answers about `shift` wrong (11 hours cost 195). It tries up to 400 now. No question or answer changed.

## 4. Time

One process with nothing beside it, five rounds in turn, the median of each question, in ms: middle, 95% and slowest. The questions were chosen before the run.

| Questions | | The second change, from today's request | Step M172's reader, where it reads the query | The whole reply for the request written again |
| --- | ---: | --- | --- | --- |
| Step M172's 33 | 33 | 441, 800, 803 | 122, 699, 728 | 731, 1,144, 1,216 |
| Step M171's desk | 34 | 139, 184, 185 | 132, 150, 150 (11 of them) | 211, 273, 273 |
| `twice` | 10 | 61, 78, 78 | | 92, 109, 109 |
| `shift` | 4 | 66, 69, 69 | | 92, 92, 92 |
| `crates` | 5 | 66, 98, 98 | | 99, 141, 141 |

- **Reading named sums costs time where step M172's reader would do.** Question by question it is 59 ms slower in the middle and 334 ms at most. **14 of the 18 questions about the six large desks lose more than 100 ms**, between 116 and 334, and `summary.txt` names each. Those desks have no named sums, so step M172's reader could go first there.
- Writing the request again takes longer because it is searched for a plan first. That isn't a faster search here.
- Nothing that exists today gets slower, and no question takes a second.

## 5. What isn't shown

- **First unmet obligation: choosing the first change.** The user has to name it, as in step M172.
- A guard on an unknown that is bound inside the value of a name isn't read (`partly`), and then nothing is said about a change.
- A query with a choice is step M180's, and a requested value step M179's. They aren't combined with this.
- More than two changes.

## 6. How to check it

`lake build Cleap.Tests.M183Tests` computes the replies again and stops if one changes. For the count: `lake build Cleap.Bridge.M172Client Cleap.Bridge.M183Client`, then `lake build` in `scripts/m183`, and `python3 scripts/m183/run.py ask DIR`, about 11 minutes with four processes. `python3 scripts/m183/run.py tables scripts/m183/runs.jsonl scripts/m183/times.jsonl`
judges the recorded answers again in half a minute and prints `summary.txt`.
