# Report: step M188 (how an input has to change so that one requested number is a result)

30 December 2026 · brief: `doc/TASK-LEAN-AFTER-1440.md`, M188 (PR 1508) · base: main 9af8c368, Lean 4.36.0 · theory: `Cleap/Bridge/M188Fixed.lean` · search: `M188Seek.lean` · queries: `M188Client.lean` · tests: `Cleap/Tests/M188Tests.lean` · measurement: `scripts/m188` · trace: `doc/trace/M188.md`

**The nearest change can be found for one requested number, with the existing search.** Of 1,109 requests, 992 have the number excluded. For these, 3,206 directions were asked: 3,201 answers are exact and 5 are partial. **None is wrong**, compared with trying every case without Lean.

- **It is another question than "any result".** Of 705 nearest numbers, 508 are further away than the nearest for any result. `boxes` at 8 has a result at 6 and 10, the result 3 only at 18.
- **Nothing new is searched or trusted.** The question about the number m is the question about any result for the query with one more guard, "the result is m".
- Only a command for the tests has it. No public command, message, rule or default changes.

## 1. What is proved

| Statement | What it says |
| --- | --- |
| `pin_derives` | The query with the guard has the result m and no other, exactly where the query has it |
| `ways_pin` | It has the same alternatives in the same order, each with the guard |
| `fixed_reading` | An accepted answer holds for the request's own term, input and value, by `Nearest.For` |
| `again` | With the new number, the same request has a "yes" |
| `no_nearer` | For one number, an input never has to change less than for any result |

**The requested value stands once in `Nearest.For`**, for today's input and for the new one, so it can't change between them. The guard doesn't occur in it.

"Exactly n" says: the value is a result at n, by the alternative that is named, and it is no result at any number between today's and n, by any alternative. "At least" and "is enough" say one half each.

**Another design** was to repeat step M180's statement and proofs with step M179's rows for a value. It would need a second reader, check and soundness proof. With the guard all three stay as they are.

## 2. The cases of the brief

| Case | Request | Line |
| --- | --- | --- |
| Another change than for any result | `boxes` 8 for 3 | size, for the result 3: exactly 10 more is enough (18), by alternative 1 of 2 |
| Reversed alternatives | `boxes` 8 for 2 | exactly 2 more is enough (10), by alternative 2 of 2 |
| | `turned` 8 for 2 | exactly 2 more is enough (10), by alternative 1 of 2 |
| Tie between directions; the result 0 | `rest` 4 for 0 | exactly 1 more is enough (5), by alternative 2 of 3; exactly 1 less is enough (3), by alternative 1 of 3 |
| The input becomes 0 | `rest` 1 for 0 | exactly 1 less is enough (0), by alternative 3 of 3 |
| A nearer alternative that is open | `nearer` 6 for 1 | 5 less is enough (1), by alternative 2 of 2; at least 1 less is needed (5), and whether a smaller change is enough is undecided, since alternative 1 of 2 is open |
| The same query for another number | `nearer` 6 for 3 | exactly 3 less is enough (3), by alternative 2 of 2 |
| An impossible number | `boxes` 8 for 5 | no number helps while the other inputs stay as they are |
| Eight alternatives | `eight` 14 for 12 | exactly 2 less is enough (12), by alternative 4 of 8 |
| Nine alternatives | `nine` 14 for 3 | only said where the fast search answers |

**Ties between alternatives**: 36 of the nearest numbers are reached by several. The first is named each time.

## 3. The count

The requests and rules were committed before the run (`PROTOCOL.md`).

| Queries | Requests | A result today | Excluded | Exact | No number helps | Partial |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `boxes` | 138 | 5 | 133 | 88 | 178 | 0 |
| `turned` | 138 | 5 | 133 | 88 | 178 | 0 |
| `rest` | 96 | 16 | 80 | 90 | 70 | 0 |
| `total` (no choice) | 42 | 6 | 36 | 31 | 113 | 0 |
| `ride` | 75 | 15 | 60 | 41 | 199 | 0 |
| `odd` | 3 | 0 | 3 | 0 | 6 | 0 |
| `pairUp` (four alternatives) | 56 | 8 | 48 | 33 | 159 | 0 |
| `eight` | 20 | 4 | 16 | 10 | 22 | 0 |
| Step M180's stopping queries, and `nearer` | 65 | 1 | 64 | 44 | 79 | 5 |
| 40 random queries | 304 | 40 | 264 | 173 | 883 | 0 |
| 12 queries with gaps | 119 | 12 | 107 | 77 | 351 | 0 |
| Step M171's desk (no choice) | 53 | 5 | 48 | 30 | 258 | 0 |
| **All** | **1,109** | **117** | **992** | **705** | **2,496** | **5** |

- **The five partial answers** are all of `nearer` for the number 1, whose first alternative is built to stop the search. Upwards from 4 it is undecided. Downwards from 4, 6, 8 and 11 the number 1 is enough and isn't called exact.
- **Asked again**, the public command says "has a result" at all 709 new numbers, and "excluded" at the 599 numbers just before them that aren't today's.
- **For `boxes`, `turned` and `rest`** the plain replies for every size and number are in the records. 6,732 of them were read as the exhaustive re-entry, and every line agrees.
- **Can the judge fail?** 5,638 wrong answers were made from the right ones. All were noticed.

## 4. Changes for any result

This step changes no code of theirs. `scripts/m180a/check.py` was run again on the base: 590 of 596 lines are as recorded in step M180. The other six are `stops` at 4 and 5, which step M182A changed and `REPORT-M182A.md` names: the table was asked before, and the search answers now. **No repair is lost.**

## 5. Time

One process with nothing beside it, five rounds in turn, medians in ms. "One input" is both directions, on top of the plain reply.

| Queries | Inputs | Plain reply: middle, slowest | One input: middle, 95%, slowest |
| --- | ---: | --- | --- |
| `boxes` | 23 | 30, 31 | 79, 84, 96 |
| `rest` | 13 | 26, 27 | 75, 85, 85 |
| `total` | 12 | 21, 21 | 56, 83, 83 |
| `ride` | 20 | 27, 28 | 64, 67, 67 |
| `pairUp` | 16 | 78, 80 | 170, 193, 193 |
| `eight` | 3 | 182, 185 | 399, 400, 400 |
| Stopping queries | 10 | 35, 39 | 87, 736, 736 |
| Step M171's desk | 24 | 45, 46 | 111, 164, 165 |

Nothing that exists today gets slower, since the line is an extra one on request. 47 of the 121 inputs take over 100 ms: `pairUp`, `eight`, part of the desk, and `nearer` 6 for 1 (736 ms, where a search stops). `summary.txt` names each.

## 6. What isn't shown

- **First unmet obligation: a query whose value isn't a number.** `pin` compares a number.
- More than eight alternatives, or a query that the fast search doesn't answer: nothing is said about a change, as for any result.
- One input changes and the others stay. The nearest change of several at once isn't looked for.
- **Whether `#logic_neg_find (changing := x)` should answer this for a requested value** is a change to a public command, and Tim's to decide. Today it says that a change is only said for any result.

## 7. How to check it

`lake build Cleap.Tests.M188Tests` computes the replies again and stops if one changes. For the count: `lake build Cleap.Bridge.M188Client Cleap.Bridge.M180Client Cleap.Bridge.M171Client`, then `lake build` in `scripts/m188`, and `python3 scripts/m188/run.py ask DIR` (3 minutes), `again DIR` and `time DIR` (1 to 2 minutes each). `python3 scripts/m188/run.py tables scripts/m188/runs.jsonl scripts/m188/again.jsonl scripts/m188/times.jsonl` judges the recorded answers and prints `summary.txt`.
