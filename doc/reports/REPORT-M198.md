# Report: step M198 (what a partial repair leaves open, and why)

30 December 2026 · brief: `doc/TASK-LEAN-AFTER-1508.md`, M198 (PR 1570) · base: main 001d87805, Lean 4.36.0 · theory: `Cleap/Bridge/M198Gaps.lean` · search and words: `M198Seek.lean` · queries: `M198Client.lean` · tests: `Cleap/Tests/M198Tests.lean` · measurement: `scripts/m198` · trace: `doc/trace/M198.md`

**Where `#logic_neg_find (changing := x)` can't say "exactly", this step says which numbers are still open, by which alternative, and which search stopped there at which limit.** All 5,668 answers agree with a full count, all 9,437 stopped questions agree with separate counters, and **every complete line is the command's, letter by letter**.

- **The open intervals are all that prevents "exactly"**: a number that is enough is the nearest one if and only if no open interval has a result. That is proved (`least_iff`).
- **It is the command's own search.** With the reasons left out it is the same function (`one_same`), so it asks no question more.
- **Two weak spots of the command's line came up** (section 3). In one it doesn't mention a number that its own search has found.
- Only the tests use this. No public command, message, limit or default changes.

## 1. What it says

`twoStops` at 6 has three alternatives. The command, and then this step:

```
need: 3 less is enough (3), by alternative 3 of 3; at least 1 less is needed (5), and whether a smaller change is
enough is undecided, since alternative 1 of 3 is open (the fast search reached one of its own limits) and
alternative 2 of 3 is open (the fast search reached one of its own limits)

need: 3 less is enough (3), by alternative 3 of 3; at least 1 less is needed (5), and whether a smaller change is
enough is undecided, since alternative 1 of 3 is open from 5 down to 4 (asked down to 5, the first search reached
its limits (1000 divisions; 60 facts), and the second one reached its limits (500 steps; 300 divisions; 40 facts);
beyond 5 it wasn't asked) and alternative 2 of 3 is open at 4 (asked down to 4, the first search reached its limits
(1000 divisions; 60 facts), and the second one reached its limits (300 divisions; 40 facts))
```

So 5 is settled for the second alternative and open for the first, and nobody has asked the first one about 4.

## 2. The cases of the brief

| Case | Query | What happens |
| --- | --- | --- |
| A distant number, then a nearer stop | `farFirst` at 8 | 8 less is enough. The question down to 6 stopped, so 7 down to 1 is open |
| Two alternatives, different reasons | `twoStops` at 6 | above: two intervals, two lists of limits |
| An unread branch | `unread` at 6 | open from 7 on, and from 5 down to 4: no search ran there. 3 less is enough by the other one |
| Which interval prevents "exactly" | `least_iff`, `no_gap` | exactly those with a result in them. With none open, the number is the nearest |
| Whether a second search ran | `Stops`, step M194A's type | said for each interval, and why there was none |
| Complete answers | `boxes` at 8, and all 3,104 complete lines of the count | the command's words |

`parts_ok` proves every exclusion about the query itself, and Lean's kernel checks its evidence. **That a search stopped isn't evidence** and changes no exclusion. It is only shown.

## 3. What came up

1. **For a query without a choice the command leaves out a number that its search has found.** At 8 `farFirst` says "at least 1 less is needed (7), and whether that is enough is undecided". That 8 less is enough (0) was found first. With a choice the command does say it. With its own limits none of the count's requests shows this; with smaller ones 49 directions do.
2. **It says "undecided" where no number is left.** If today's number is 0 there is no less, and next to today's number there is nothing nearer. The command calls such a direction open when its question stopped, and this step doesn't (169 directions, all with smaller limits).
3. **242 stopped questions were asked again** in the same words, and stopped again: the search makes more than one pass over the alternatives. It cost time and changed nothing.
4. **Most intervals reach beyond the last question**: 105 of 110 with the command's limits. After a stop the search doesn't ask about the numbers behind it, so "the search failed there" would be wrong for them. This step says "beyond 5 it wasn't asked".

Points 1 and 2 leave no wrong answer, only a weaker one than is known.

## 4. The count

1,124 requests, about each input. The small desks have four settings, because the command leaves none of their directions open. A direction counts where today's input has no result.

| Requests | Limits | Directions complete | Open | A number is enough | Only a bound | Nothing known |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Small desks, any result | the command's | 962 | 0 | | | |
| | 4 steps | 698 | 264 | 115 | 17 | 132 |
| | tables of 4 bits | 93 | 869 | 73 | 0 | 796 |
| | one round | 835 | 127 | 89 | 10 | 28 |
| Small desks, one number | the command's | 806 | 0 | | | |
| | 4 steps | 663 | 143 | 50 | 7 | 86 |
| | tables of 4 bits | 76 | 730 | 24 | 0 | 706 |
| | one round | 779 | 27 | 6 | 10 | 11 |
| Hard desks with alternatives | the command's | 839 | 57 | 32 | 17 | 8 |
| Hard desks alone, any result | the command's | 630 | 42 | 0 | 34 | 8 |
| Hard desks alone, one number | the command's | 213 | 11 | 0 | 7 | 4 |

- **Every interval** was compared with trying each number from 0 to 160 in each alternative, without Lean. The nearest result was always in an interval if it wasn't the number that is said.
- **Every stop** was compared with counters for steps, divisions, facts and table sizes, which the search doesn't have. Of 9,437 stops 583 had a second search. For the others it was the limit for tables (7,674) or for steps (1,179) that allowed none, and once the first search had left no division out.
- **The command's line** was put together from the intervals by the program: the same for all 5,668.
- **Can the judge fail?** It noticed all 6,818 wrong intervals (one number too short, or an exclusion one too far) and all 46,583 wrong lists of limits. A list is only made wrong where the counters can tell: if the last step allowed was made and no other wanted, they can't.
- **Two alternatives with different reasons in one direction** occur in no request of the count. Only `twoStops` shows them.

**Changed after the run**, all in the program that compares, and no answer of Lean's: it had used one requested number's count for all numbers of the same query, which made it refuse right answers. It didn't know three habits of the command's line (section 3, point 2; and that "alternative 1 of 1" is named only for one requested number with a number that is just enough). It also made some lists of limits wrong that no counter can tell from right ones. The first run was stopped, because it searched each request three times, and begun again.

## 5. Time

The line about one input, for the hard desks at (8, 4), one process with nothing beside it, three rounds with the order changed each time, medians in ms.

| Lines | The command's: middle, all | With intervals: middle, all |
| ---: | --- | --- |
| 336 | 227, 201.4 s | 244, 199.0 s |

- **No loss in the sum**, which is what `one_same` leads to expect: the searches are the same.
- **27 lines are more than 100 ms slower by their medians, and 32 are more than 100 ms faster.** Such requests vary by themselves: the command's own line differs by more than 100 ms between the rounds for 115 of the 336. Three of the slower ones were slower in every round: `drawn19` alone, `long_held1` alone, and `long_held5` alone for 5. All that are slower:
  - with alternatives: `drawn13` need 1491 → 1753, `drawn2` need 3314 → 3463, `drawn4` need 2621 → 3086, `drawn5` need 2949 → 3372, `drawn6` need 3105 → 3227, `long_held16` need 1845 → 1979, `long_held3` need 2215 → 2561, `long_no` need 1318 → 1623, `long_open` need 7448 → 7681, `trap1` need 666 → 1009, `trap3` need 326 → 431, `trap4` need 369 → 521
  - alone: `drawn18` need 443 → 562, `drawn19` need 517 → 846, `drawn2` need 1454 → 1818, `drawn5` need 2414 → 2815, `long_held0` need 2254 → 2414, `long_held1` need 1792 → 2159, `long_held12` need 2450 → 3571, `long_held15` need 2941 → 3208, `long_open` cap 335 → 463, `long_yes` need 1791 → 1977, `trap5` need 224 → 357
  - alone, one number: `drawn18 = 4` need 436 → 569, `drawn4 = 7` need 1644 → 1931, `drawn5 = 5` need 2733 → 3267, `long_held5 = 5` need 1508 → 1907

## 6. What isn't shown

- The count can't settle the hard desks whose guards nobody can decide. There one of the two possibilities has to fit everything that is said about the desk.
- An open interval may be wider than it needs to be: a farther question might exclude more. This step asks none, as the brief wants a replay.
- **Whether the command should say this** is Tim's to decide, and so are points 1 and 2 of section 3.

## 7. How to check it

`lake build Cleap.Tests.M198Tests` computes the replies again and stops if one changes. `python3 scripts/m198/measure.py tables scripts/m198/data` judges the recorded answers in two minutes, without Lean, and prints `summary.txt`. To ask again: `lake build` in `scripts/m198`, then `python3 scripts/m198/measure.py ask DIR` (about an hour with four processes) and `time DIR`.
