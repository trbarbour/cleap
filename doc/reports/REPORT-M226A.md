# Report M226A: `#logic_neg_find` reads a `match` on a number

2 January 2027 · decision: Tim, 2 January, "Add it" · study: `doc/reports/REPORT-M226.md` · base: step M226 (PR 1773) · trace: `doc/trace/M226A.md`

@@LEAD@@

## What changed

`#logic_neg_find` tries up to three readings of a query, and a later one only where the ones before leave something unread:

1. as it was written;
2. with the unknowns, guards and choices of its names in front (steps M202A and M211A);
3. **new: with a case for 0 and one for a successor, for each number that it matches on** (`M226Number.split`). This is tried only if the query matches on a number and has at most eight cases.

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

@@TIME@@

## Limits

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
