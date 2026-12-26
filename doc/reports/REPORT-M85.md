# Report: step M85 (what a finder's report of its work stands for)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-811.md`, M85 (PR 867) · base: main 01be3ec8, Lean 4.36.0 · model: `Cleap/Bridge/M85Work.lean` · tests: `M85Tests.lean` · measurement: `scripts/m85` · trace: `doc/trace/M85.md`

**Step M63's report is honest but short: the simplex steps and divisors it reports are exactly those it makes, on every exit. It leaves out one or two tables, the replay, and how large a step is.** The first two are proved and counted in the compiled program. The size matters for time: among requests with the same kind of ending, the time for one reported step varies sixfold.

- **Proved for all requests and limits:** a twin of the finder that counts its calls is the same function (`find_value`). Its bill and the report satisfy the equations of section 2 (`find_bill`).
- **Seen in the compiled program:** on 200 or 400 requests under each of six sets of limits, the calls counted from outside are the model's, for each request and each kind of call.
- **The control is caught.** Step M51 has the same replies and reports the same 3,856 steps as step M75, and makes 5,593. The model says so for each request.
- **For limits on time, count entries.** One reported step of the finder costs between 3.7 and 22.9 microseconds in the middle 80% of the requests that end in the first part.

No rule, table, command or default is changed.

## 1. Calls, operations and time

| | What it is | How it is known here |
| --- | --- | --- |
| **Calls** | events of the program: a first table, a simplex step, a point tried, a fact offered, a divisor, a replay | counted by the model, and in the compiled program by a tool that watches it from outside |
| **Operations** | work inside a call: entries worked out by a simplex step, lines worked out by a replay | the same |
| **Time** | what a run takes on one machine | measured only. No theorem here speaks of it |

An equality of functions says nothing about the first two. Steps M51 and M75 are equal as functions, and their calls differ.

## 2. The equations

`b` is the bill over both parts and `u` the report.

| Equation | Theorem |
| --- | --- |
| `b.pivots = u.pivots` | `find_bill` |
| `b.divisors = u.divisors` | `find_bill` |
| `b.tables = u.rounds +` one for each part that ended within a round | `find_bill`, `begun` |
| `b.replays =` one for each part that ended with an exclusion or a refused derivation | `find_bill`, `replayed` |
| lines of an accepting replay `=` lines of the evidence | `first_lines`, `later_lines` |

By exit:

| A part ends with | Tables beyond the reported rounds | Replays |
| --- | ---: | ---: |
| an exclusion | 1 | 1 |
| a point | 1 | 0 |
| no new fact, the limit of facts or of the archive, the limit of simplex steps | 1 | 0 |
| a derivation that the check refuses | 1 | 1 |
| the limit of rounds | 0 | 0 |

A stop for want of divisors is no exit of its own: the search goes on without them, and the equations hold as they are. They hold from any point of each part (`opening_cost`, `rounds_cost`), so the second part is charged for its own work only. It is handed the first part's end as a value and runs nothing of it again.

| Design choice | Instead of | Why |
| --- | --- | --- |
| A twin that returns its bill beside the value, proved equal to the finder | a number of calls as a property of the finder | a function has no number of calls. The twin has one, and its text shows where each is charged |
| Each part's equation is about what is left of its allowances (`Settled`) | one equation for the whole finder | it needs no assumption on where the part starts, so both parts and all rounds use the same lemma |
| Entries as the operation of a simplex step | digits | an entry is what the program calls a function for, so the count can be compared. The length of the numbers is the subject of steps M76 and M83 |

## 3. The compiled program against the model

`callgrind` counts calls in the compiled program without a change to its source or emitted code. A mark before and after each search separates the requests.

| Limits | Finder | Requests | All counts equal | Reported steps | Counted steps |
| --- | --- | ---: | ---: | ---: | ---: |
| 60 facts, all divisors | M63 | 400 | 400 | 3,856 | 3,856 |
| | M75 | 400 | 400 | 3,856 | 3,856 |
| | M51 (control) | 400 | 400, with the first part twice | 3,856 | 5,593 |
| 20 divisors for each part, larger coefficients | M63 | 200 | 200 | 4,192 | 4,192 |
| 6 facts | M63 | 400 | 400 | 5,735 | 5,735 |
| 1 round | M63 | 400 | 400 | 3,699 | 3,699 |
| 6 simplex steps | M63 | 400 | 400 | 1,046 | 1,046 |
| 3 lines of archive | M63 | 400 | 400 | 4,603 | 4,603 |

These runs contain answers of both parts, and stops at each limit. Of the 200 requests with 20 divisors, 55 left some out. No derivation was refused in them, so that row of section 2 rests on the theorem alone. Steps M51 and M75 make their divisors as a list, without a call for each, so for them seven of the eight kinds are compared.

**This is an observation about one compiler and these requests.** A later compiler may share or repeat a call. `counts.py` fails if a single request differs.

## 4. Time

3,000 new requests with all divisors, five runs, medians for each request.

| Time of step M63 | First part answers | Second part |
| --- | ---: | ---: |
| for one reported step, median | 6.2 µs | 18.3 µs |
| the same, middle 80% of requests | 3.7 to 22.9 µs | 11.9 to 32.4 µs |
| for one entry, median | 161 ns | 196 ns |
| the same, middle 80% of requests | 115 to 301 ns | 95 to 454 ns |

- **The same report can hide twice the work.** `X:2069` and `X:2023` both report 2 rounds, 22 steps and 47 divisors. The first works out 1,824 entries in 0.34 ms, the second 3,570 in 0.63 ms.
- **In all, entries follow the time a little better than steps** (correlation 0.97 and 0.95). For one entry the median hardly depends on the part, and for one step it triples. In the second part the spread isn't smaller, because its many divisors and sums cost time that no entry shows.
- **Step M51 against step M75:** 1.8 times the time where the first part answers, and 1.4 times where the second does (medians over requests). The totals of the two runs of this measurement differ by a factor of 1.13 and 1.25, so the clock isn't good enough for a second digit.
- **The replay is short.** 1,695 replays worked out 1,845 lines in all.

## 5. What this doesn't say

- The sum that precedes a replay, the choice of a column, the comparison of facts and the length of numbers aren't on the bill. Section 4 shows that the bill explains most of the time, not all.
- The model covers step M63 with any limits. For steps M51 and M75 it applies where no divisor is left out (`duplicate`).

## 6. Proposal

Add the entries of the simplex steps to the finder's report when it is next revised, and use them instead of steps for an allowance that is meant to limit time. They cost one multiplication and one addition for each step, if the table's shape is used.

## 7. Commands and checks

`lake build Cleap.Bridge.M85Tests` runs the proofs and tests. `scripts/m85/run.sh DIR` repeats the measurement in about 5 minutes (`recorded.txt`, `PROTOCOL.md`). Axioms: at most `propext` and `Quot.sound`.

**Run locally**, all with exit code 0, on Lean 4.36.0, on the base 01be3ec8: `lake build --wfail` (2,567 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.
