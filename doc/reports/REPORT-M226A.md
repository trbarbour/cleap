# Report M226A: `#logic_neg_find` reads a `match` on a number

2 January 2027 · decision: Tim, 2 January, "Add it" · study: `doc/reports/REPORT-M226.md` · base: step M226 (PR 1773) · trace: `doc/trace/M226A.md`

**`#logic_neg_find` now answers such queries by itself: for the games evening of `scripts/lu13/NEAREST.md`, 5 seats for 14 players and 8 for 16.** Of 5,870 earlier requests 473 have another reply, and each of these is a full answer now. No answer was lost and none is wrong. An answer about a `match` takes 0.2 to 2.0 seconds, 0.7 in the middle. The open reply of before took 0.2 to 0.5. A request that isn't answered better is more than 100 ms slower in one query only, which was made for that.

## What changed

`#logic_neg_find` tries up to three readings of a query, and a later one only where the ones before leave something unread:

1. as it was written;
2. with the unknowns, guards and choices of its names in front (steps M202A and M211A);
3. **new: with a case for 0 and one for a successor, for each number that it matches on** (the cases of step M226). This is tried only if the query matches on a number and has at most eight cases.

The graph, the table and the other commands are as before. The public `#logic_graph` is enough.

**What the kernel checks.** The statement is about the query as it was written. Beside the answer about the cases stands the proof that they have the query's results: `same_cases` for today's inputs, and `same_changed` for each other number of an input. Only `propext` and `Quot.sound` are used.

**How the cases are worked out** (`M226Cases.go`, `Steps`). Compiled code does it, in a few milliseconds, and it stops as soon as there would be more than eight. It hands the kernel its steps, each with the term before and the term after written out: what a name has in front, the alternatives, the two cases of one number. `Steps.iff` says that steps of these kinds lose no result and add none, and the kernel checks each step. So a mistake in the compiled code can only lead to a refusal (`M226ATests`: two cases that change places are refused).

My first version let Lean compute `M226Number.split` instead, in each check again. Lean computes only what it needs at the moment, so every later step started again from terms that were half worked out. That took 1 to 6 seconds for a request, and 5 seconds for nothing where there were sixteen cases.

**What the reply says.** The alternatives aren't those of the definition, so the reply lists them:

```text
the query matches on a number, and each alternative here has one of its cases:
  alternative 1 of 3: alternative 1 of the query's 2
  alternative 2 of 3: alternative 2 of the query's 2, number 1 is 0
  alternative 3 of 3: alternative 2 of the query's 2, number 1 is a successor
seats, for the result 14: exactly 1 more is enough (5), by alternative 3 of 3
```

The unknowns keep their names (`team`). The names are found by marks in a copy of the query that is never searched or checked, so a mistake there could only make a name wrong. A predecessor has no name in the query that is kept, and shows as `unknown 2`.

## Earlier requests

Each was asked again and compared letter by letter with the record. Each reply that differs was compared with a truth computed without Lean.

| Requests | Number | The same | Now answered, open before | Answered by the table before | Wrong or lost |
| --- | ---: | ---: | ---: | ---: | ---: |
| Steps M211 and M217 | 1,912 | 1,467 | 445 | 0 | 0 |
| Recommended numbers and their neighbours, asked directly | 51 | 47 | 4 | 0 | 0 |
| Step M198A's lines | 2,089 | 2,089 | 0 | 0 | 0 |
| Plain requests of steps M170, M174 and M143A | 1,818 | 1,794 | 16 | 8 | 0 |

So 473 of 5,870 replies differ, and each is a full answer now. All are about queries that match on a number.

Four replies in the tests of steps M163A, M170, M171 and M192 change too, for the same reason: two results, and two times "no result" with the alternatives. For `partly` it also says how `lo` has to change (from 5 to 3), which the table couldn't. The private copy of the search in `M197Found` makes the new reading as well, so it still is what the command does.

**The truth itself had a fault, which this comparison found.** In step M217's `idle_match` one unknown has no upper bound, and the truth stopped at 40. So it took 45 for a value that the query never has, and nine correct replies counted as wrong. The query has 45, as 4 + 41. `check.py replies` now goes up to 199 there. Step M217's own replies aren't touched: they left all nine open.

## Generated queries

The queries of step M226, now through the public `#logic_graph` and `#logic_neg_find` alone.

| | Queries | Requests | Answered | Open | Wrong |
| --- | ---: | ---: | ---: | ---: | ---: |
| Seed 13 | 40 | 200 | 200 | 0 | 0 |
| Seed 14 | 40 | 207 | 201 | 6 | 0 |
| Seed 15 | 40 | 199 | 199 | 0 | 0 |
| Seed 16, drawn after the last change | 40 | 210 | 200 | 10 | 0 |

**The rule was that every query with at most eight cases has an answer. Two of the 160 break it.**

- `q14_31` (6 requests) has ten cases, so the rule doesn't cover it.
- `q16_2` and `q16_34` (10 requests) match on a sum like `n + y`, where `y` is a name whose guard can fail. Then `y` has no number, and `n + y` still is a successor if `n` is, so the query can have a result. The case "`n + y` is `p + 1`" would lose that result. So the split leaves this `match` alone, and the reply stays open. Taking cases on `n` first would read it.

**Seed 15 found a real gap at first.** `q15_8` and `q15_25` stayed open with six and five cases. A name stood before a choice, and only one alternative needed it. After the choice the alternatives weren't looked at again. `M226Number.cases` now does that (`cases_iff` has the same statement, and `M226ATests.halved` is the small example). Everything in this report was measured after that change.

## Time

Step M226's checkout, where the command is that of main, and this one: four processes in the order before, after, after, before, two rounds in each, nothing else running. Medians of all rounds, ms.

| Requests | Number | Before: middle, ninth tenth, longest | Now |
| --- | ---: | ---: | ---: |
| Queries with a `match` (12 of seed 13) | 58 | 247, 490, 520 | 683, 1,303, 2,001 |
| Step M217's sample, a change | 149 | 519, 1,209, 1,462 | 511, 854, 904 |
| Step M217's sample, plain | 46 | 158, 281, 466 | 152, 226, 509 |
| Cases made in vain | 20 | 256, 578, 585 | 322, 630, 716 |

**More than 100 ms slower are 63 requests, and 61 of them were open before and are complete now.**

- 47 of the 58 with a `match`: 106 to 1,493 ms more. The slowest, `q13_6`, has six cases and asks for a change. It takes 2.0 seconds, before 0.5.
- 14 of step M217's sample: 108 to 286 ms more. 54 requests of that sample are complete now. Of these 32 are faster, by up to 610 ms, since the table isn't asked any more.
- **Two get nothing for it.** In `vain inside` one way is a number and the other a `match` on a recursion that no reader reads. Asked again, in eight processes, five rounds in each:

| Request | Before | Now |
| --- | ---: | ---: |
| at 12, any, a change | 310 | 441 |
| at 4, for 3, a change | 534 | 699 |

Requests that have the same reply as before differ by less than 75 ms in step M217's sample. A query with sixteen cases takes as long as before.

## Limits

- **First unmet obligation: a predecessor has no name.** It shows as `unknown 2`, although the definition calls it `rest`. Only the definition's text has that name, not the query that is kept.

- At most eight cases. Cases that their guards exclude count too. Such a query has the reply of before.
- A `match` on a name or sum that may have no number, as in the two queries above.
- A `match` inside a recursion's step, and products.
- Where a `match` is on a `Bool`, step M225's private command is still needed.
- `#logic_neg_show` and the tables don't read cases.
- A reply that stays partly open also quotes the table, and that part counts the query's own alternatives.

## Reproduce

```sh
lake build Cleap.Tests.M226ATests
python3 scripts/m217a/check.py new DIR && python3 scripts/m217a/check.py lines DIR && python3 scripts/m217a/check.py plain DIR
python3 scripts/m226a/check.py replies DIR
python3 scripts/m226/measure.py before 16 40 DIR && python3 scripts/m226/measure.py judge DIR/16.jsonl
python3 scripts/m226a/check.py time DIR CHECKOUT_BEFORE
```
