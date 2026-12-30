# Report: step M194 (which limit stopped which search)

30 December 2026 · brief: `doc/TASK-LEAN-AFTER-1440.md`, M194 (PR 1508) · base: main 9af8c3685, Lean 4.36.0 · words and theorems: `Cleap/Bridge/M194Stops.lean` · tests: `Cleap/Tests/M194Tests.lean` · measurement: `scripts/m194` · trace: `doc/trace/M194.md`

**Since step M182A `#logic_neg_find` may search twice, and its message doesn't say so.** A private version names both searches and the limits that each reached, or says why there was no second one. No answer changes, by theorem. In 572 messages every named limit agrees with counters that the search doesn't have.
In 1,759 requests, asked with both messages, 307 replies name a stopped search. They have other words there and nothing else, and the other 1,452 replies are the same. No command changes. Whether the command gets these words is Tim's to decide.

## 1. What the message says today

Where `1981a + 182b + 315c + 354d = 6933`, both searches stop. Today:

```
asked the query's table, as `#logic_neg_show` does, since the fast search reached one of its own limits:
```

With both searches:

```
asked the query's table, as `#logic_neg_show` does, since the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (300 divisions; 40 facts):
```

The audit found five things that a user can't see today:

1. That there was a second search at all, and what stopped it.
2. That there was none, and why.
3. Any limit, for a query without a choice. They are named only for an alternative of a choice, or if the table stops too.
4. The value of a limit. The two searches have different ones.
5. What "a divisor wasn't tried" means. It is said where the divisions were used up, and also where they were left out because no more facts fit. The second is really the limit for facts, in all 1,268 halves of a search that had it.

## 2. One example for each distinction

Each is a test with its whole message.

| What happened | After "since" |
| --- | --- |
| Both searches stopped | the first search reached its limits (1000 divisions; 60 facts), and the second one reached its limits (300 divisions; 40 facts) |
| No second search, because of the steps | the first search reached its limits (2000 steps; 1000 divisions; 60 facts), and no second search is made after the limit for steps |
| No second search, because of long numbers | the first search reached its limits (numbers of 1024 bits in a table, where about 1069 were needed), and no second search is made after the limit for the numbers in a table |
| No second search, because no division was left out | the first search reached its limits (0 rounds), and there was no second search, since no division was left out |
| One alternative of a choice | alternative 1 of 2 is open, since the first search ..., and the second one ... |
| The table stopped too | the same words, and then the table's limit as today |
| Lean's heartbeats stopped the fast way | as today: the fast way used up its share of Lean's heartbeat limit |
| The second search answers | the answer as today. Nothing is said about searches |

The fourth didn't happen in any of 13,419 searches with the command's limits. The example has a search that may make no round.

## 3. What is proved

| Statement | What it says |
| --- | --- |
| `look_same` | The answer, and the first search's limits, are those of the command's search |
| `look_stops` | There is something to say about limits exactly where there is no answer |
| `whyNot_missed` | "No second search" is said exactly where the command makes none |
| `mem_reached` | Each kind of limit that was reached is named, once, and no other |

## 4. Against traces

Step M182's 13,399 searches and step M186's 20 slow ones. The first search answers all but 911. Of these the second one answers 339. In 219 both stopped, in 242 there was no second search because of the steps, and in 111 because of long numbers.

Each of the two searches ran again with counters for its steps and divided facts, and once more with 65,536 bits for a table, to see how long the numbers get. The limits are written down in the program that compares, and not taken from Lean.

- **All 572 messages agree with the counters**, and so does whether there was a second search.
- **Can the comparison fail?** 3,353 wrong lists were made from right ones, with a limit left out or one more named. It noticed all of them. It also noticed an error of its own: in the first run its counter missed the refused number.
- **One search made exactly its 500 steps** and ended for another reason. Its message doesn't name the steps, and none was refused.
- 18 different messages came up, apart from the length of a number.

**A limit that is named isn't always what a user would have to raise.** The search goes on after a sum that is too long or a fact that doesn't fit. So the list says what was in the way, and not which one alone would be enough. These limits have no option, so there is nothing to set either.

## 5. Replies

Each request was asked today and with both searches, and the whole texts were compared.

| Requests | The same, no search named | Other words for a stopped search, nothing else | Anything else |
| --- | ---: | ---: | ---: |
| Queries with alternatives, step M186's, at 200,000, 50,000 and 10,000 | 237 | 30 | 0 |
| Step M182's queries | 338 | 277 | 0 |
| The recorded requests of steps M170 and M174 | 877 | 0 | 0 |
| All | 1,452 | 307 | 0 |

Every successful reply of the fast way is among the 1,452. Each table reply after a stopped search has only its first line changed. The heartbeats are the same: 10,078 million both times for step M182's queries. The times were taken beside other work, and say nothing.

## 6. If Tim wants it

The old words are in `M144Stops`, `M63Joined` and `NegFindParts`, in the tests and in the desk sessions of steps LU8 to LU10. On 30 December no waiting branch wrote them.

`M182Retry.look` would hand over the second search's limits, and `First` in `M144Stops` would carry them. The words are those of `Stops.text`. Messages in the tests and guides that name a stopped search would change with them. `(changing := x)` has words of its own for an open alternative, which this step leaves alone.

Again: `lake build` in `scripts/m194`, then `python3 scripts/m194/measure.py tables scripts/m194/data`.
