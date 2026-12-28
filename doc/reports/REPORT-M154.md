# Report: step M154 (any result of a nested sum)

28 December 2026 · brief: `doc/TASK-LEAN-AFTER-1201.md`, M154 · base: main c0e7d49f for the proofs, 9a0837b0 (with step M143A) for all runs, Lean 4.36.0 · code: `Cleap/Bridge/M154Named.lean`, `Cleap/Bridge/M154Any.lean`, tests `Cleap/Tests/M154Tests.lean`,
`scripts/m154/` (`PROTOCOL.md` was fixed before the first run, its changes are listed there) · trace: `doc/trace/M154.md`

**"Is there any result?" can be answered by the search when the result is a nested sum, or when the query names a sum.** It answers 33 of 34 new requests of that kind. `#logic_neg_find` sends all 34 to the table, which answers one. The 33 take 4.9 s in all instead of 11.8 s.

**One request is slower by more than 100 ms**: `boxes` at (5, 1), 464 ms instead of 217. The search is known to stop at its own limit there, and the table is asked after it. That one stays open in both.

**None of the 20 earlier requests that the command leaves to the table because of the query's form gains anything.** They have choices or parts that aren't sums. So the gain is with queries of a kind that the project's files don't ask yet. A total of three numbers is the simplest.

This is a study. No command, rule or table uses it.

## 1. What is answered

| Requests | | found by the search: today / here | with an answer: `show` / `find` / here | new answers |
| --- | ---: | --- | --- | ---: |
| **Nested**: `a + (b + c)`, no name in the query | 6 | 0 / 6 | 1 / 1 / 6 | 5 |
| **Named**: five queries that name sums before their guards | 28 | 0 / 27 | 0 / 0 / 27 | 27 |
| Other: a choice, and a sum with a part that isn't one | 6 | 0 / 0 | 0 / 0 / 0 | 0 |
| Existing: earlier requests left to the table because of the form | 20 | 0 / 0 | 18 / 18 / 18 | 0 |

- **Right**: all answers agree with the queries written once more in Python, where numbers up to 9 were tried. No answer is lost.
- **The tables of the new queries are mine.** Better chosen rules might have answered more. Two of the nested requests have numbers of 31 digits, where both commands of today end with Lean's depth limit.

## 2. Two things that the brief didn't expect

**A sum can be named before the guards.** The brief speaks of flattening the result. But a user who names a total will use it in the guards too:

```
let t : N := a + b
atom!(t ≤ hi) &> t
```

Step M143's `flat` leaves this as it is, and so does today's command, also for requested values. `M154Named.plain` puts the sum in the place of its name, in the guards and in the result, and takes private numbers that are bound later to the front.

**The names of the unknowns.** The commands know the names of the unknowns at the front of a query only. In this query `b` is bound after a guard, and a first version said `hi = 2 and a = 1` for `a = 2 and b = 1`. The kernel doesn't check names. `privateNames` now reads them from the whole definition, numbers the unknowns if
the count doesn't fit, and writes `b#2` for a second `b`. Today's command isn't affected, since it doesn't read such queries.

## 3. What is proved

- **`plain_derives`**: the query and its form without names have the same results, at every input, defined or not.
- **`any_iff`**: the query has a result at the actual input exactly when some numbers satisfy the rows. `M154Tests.early_iff` uses it from outside, for every value of the input: there is a result exactly when `3 ≤ hi`.
- **What the kernel checks** in a reply is about the original query. `Shown` says that its result at the given numbers, in the order in which the query binds them, is the one in the message. `Excluded` says that there is no result.
- **Wrong evidence**: 445 verdicts of the kernel, on each answer changed in up to nine ways and put to the other inputs of its query. All agree with Python. An answer "yes" is judged there by the query and not by Lean's rows.
- **Found by this**: the kernel at first accepted evidence that also named a requested value, since the statement didn't mention it. It is refused now.

A name is a position in the source language, so names used twice and names that hide others need no care of their own. The tests have both. Axioms: `propext` and `Quot.sound` at most.

## 4. Times

Whole commands, one Lean process and nothing else running, medians of three. In ms:

| | `show`: median, most | `find` | here | sums over the set: `find` / here |
| --- | --- | --- | --- | --- |
| 6 nested | 1,080, 1,609 | 1,057, 1,595 | **149, 155** | 6.1 s / **0.8 s** |
| 28 named | 210, 276 | 212, 286 | 146, 464 | 5.9 s / 4.5 s |
| 6 other | 231, 281 | 235, 295 | 248, 309 | 1.4 s / 1.5 s |
| 20 existing | 182, 1,120 | 188, 1,130 | 202, 1,138 | 6.0 s / 6.1 s |

- **Rules**: all requests of the first two sets are answered but the one of `boxes`, in less time in all, and no request of the other two sets is slower by more than 100 ms. So the condition that was fixed beforehand is met.
- **A search without an answer** costs its own time and then the table's: `boxes` at (5, 1), 247 ms and 1.6 million heartbeats more. The command has this cost already for the queries that it reads today.
- **A query that isn't of this form** pays for one more reading: 2% more heartbeats for the existing requests and 7% for the other ones. It is 36 ms at most.
- `steps` with a result is 28 to 30 ms slower than today, which has no answer there.
- `find` run twice differs by at most 126 ms, and by 3% or less over each set.

## 5. Limits

- **Only for "any result".** A requested value of a query that names a sum before its guards still goes to the table. The proofs of `plain` would serve there too.
- **A sum of numbers, not every expression**, and no choice. A match, or a choice in one part, still goes to the table.
- **Doubling.** Each unknown is written as often as it is counted, so `t1 = a + a, t2 = t1 + t1, …` doubles in length. It isn't reached in practice: from five doublings on, `#logic_graph` itself stops at the heartbeat limit, before anything can be asked.
- The evidence for "no result" is about the guards alone. It would exclude a result of any form, also a choice behind contradictory guards. That isn't used here.

## 6. If the command were to learn this

`problem` in `NegFind` would try this reading where it now gives up on "any result" because of the form: about six lines, the two modules, and `privateNames` in the place of today's names. Messages keep their form. **I recommend it**: it costs the queries that it can't read at most 36 ms here, and answers 32 requests more. `plain` could also take the place of
`flat` for requested values, so that one reading serves both. That needs the same comparison for values first. Both change a public command, so they are Tim's decisions.

## 7. Reproduce

```sh
lake build Cleap.Tests.M154Tests
cd scripts/m154 && lake build && cd ../..
python3 scripts/m154/measure.py typed /tmp/m154 && python3 scripts/m154/measure.py judge /tmp/m154
for r in 0 1 2; do python3 scripts/m154/measure.py time /tmp/m154 $r; done
python3 scripts/m154/measure.py tables scripts/m154/data   # from the records of this report; summary.txt has the output
```

About six minutes on two cores. **Trusted:** Lean's kernel for each answer; the compiler and the scripts for the counts and times.
