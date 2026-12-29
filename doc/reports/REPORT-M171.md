# Report: step M171 (changing an input where the query names its sums)

29 December 2026 · brief: `doc/TASK-LEAN-AFTER-1314.md`, M171 (PR 1379) · base: main 5a3df3da, Lean 4.36.0 · theory: `Cleap/Bridge/M171Change.lean` · search: `M171Seek.lean` · desks: `M171Client.lean` · tests: `Cleap/Tests/M171Tests.lean` · measurement: `scripts/m171` · trace: `doc/trace/M171.md`

**`#logic_neg_find (changing := x)` can also answer where a query names its totals.** Today it says that such a query isn't read. A private version asked 418 requests with a "no", for every input in both directions. **All 1,796 answers were exact**, the nearest number with a result or "none in this direction", and none was wrong, compared with trying every case without Lean.

- **How a total is written doesn't matter.** One desk or query in three forms, with a name for the sum, with the sum written out, and with an unknown for it, got the same answers at all 190 points.
- **An input can be left open with no new reader.** It is the first unknown of step M163's plan. Putting a number in afterwards gives the same rows, one by one, as asking with this number.
- **A query that is read only in part gets no number**, whatever the search proposes.
- It takes about 0.12 s for one input on top of the reply, 0.2 s at most. Where the command reads the query today, this reader takes 22 ms longer for one input.
- No command, message, rule or default changes. A tested patch of two lines is in `scripts/m171/named.patch`. Whether the command gets it is Tim's to decide.

## 1. How it works

Step M163 goes over the query once and keeps for each name one coefficient for each private unknown, and a constant. The public inputs are constants there. Here the chosen input is **an unknown that is bound before all others**, so it is open in every guard and in every name that uses it.

| Statement | What it says |
| --- | --- |
| `plan_fix` | For every term: the plan with an open input, and then the number `m` put in, is the plan with `m` from the start. Rows, constants and result are the same |
| `openRows_put` | So these are the rows of the original query at the changed input |
| `openRows_iff` | The query has a result at `m` exactly where some private numbers and `m` satisfy the open rows |
| `answer_ok` | Step M167's answer holds about the query's own term and environment |

**Both directions are proved** (`openRows_iff`). So nothing is lost by opening the input: a contradiction in the open rows is one of the query, and a solution is a result.

The search is step M167's and the words are step M167A's, both unchanged.

## 2. The cases of the brief

| Case | Where | Answer |
| --- | --- | --- |
| Named total, reused by three guards, 7 hours needed on Monday, 10 in the budget | `shared` | budget: exactly 1 more is enough (11) |
| LU7's two totals, 9 hours needed on Monday | `named`, `direct` | needMon: exactly 1 less is enough (8), for both. Today `direct` isn't read |
| Numbers that help here and there: a size of 6, 12 or 18 | `crates` at 8 | exactly 4 more (12), or exactly 2 less (6) |
| No change helps | `odd` | no number helps while the other inputs stay as they are |
| Resources run out | `shared`, one bit for each number | undecided, with the reason and no number |
| Read only in part | `partly` | no number, and the table is asked as today |
| A requested value | `direct`, value 11 | "only said for a request for any result", as today. That is step M170's |

**"Partly" matters.** Its first two guards alone would say "exactly 2 less". Its result has a `match` in it, which the rows don't read. `nothing_partly` proves that no proposal is accepted for it.

## 3. The count

The questions and the way to judge them were committed before the run. The random queries have two or three unknowns up to 3, two or three names built on each other, and at least one name in two guards. 200 of the requests are forms of 50 generated queries at different points.

| Requests | Asked | "No" | Exact number | No number in this direction | Anything else |
| --- | --- | --- | --- | --- | --- |
| LU7's session, two forms | 10 | 6 | 6 | 6 | 0 |
| The desk, three forms | 120 | 90 | 120 | 420 | 0 |
| Crates of six | 22 | 19 | 29 | 9 | 0 |
| No number helps | 3 | 3 | 0 | 6 | 0 |
| 40 random queries, three forms | 360 | 240 | 237 | 723 | 0 |
| 10 random queries with gaps, three forms | 90 | 60 | 129 | 111 | 0 |

- **How it was judged**: a program without Lean tries every value of the unknowns, for every number of the input from 0 to 120. No guard of these queries can change beyond that, so `never` is judged fully too.
- For 55 inputs a smaller and a larger number both have a result.
- **The command reads 229 of these inputs today, and says the same for all.** It doesn't read the other 669.

## 4. The command with this reader

`named.patch` changes two lines of `Cleap/Bridge/NegFind.lean`. It was applied to a copy and built.

- `scripts/m167a/check.py`: 538 requests of step M167, 646 lines about an input. Every reply is as expected (`wrong: 0`), the plain ones too.
- `scripts/lu6/check.py` and `scripts/lu7/check.py`: all 12 and all 22 replies of the two guides are printed as before.
- Every example in `Cleap/Tests/M171Tests.lean` gets from `#logic_neg_find (changing := …)` the text that `#logic_m171` gives.

The patch isn't adopted here. That is Tim's choice.

## 5. Time

One process with nothing beside it, five rounds in turn, the median of each question, in ms. "One input" is both directions, on top of the plain reply.

| Query | Plain reply: middle, slowest | One input: middle, 95%, slowest | The same with today's reader |
| --- | --- | --- | --- |
| LU7 `named` | 55, 56 | 112, 121, 121 | 99, 100, 100 |
| LU7 `direct` | 46, 48 | 128, 134, 134 | not read |
| Desk, named sums | 63, 82 | 123, 186, 201 | not read |
| Desk, sums written out | 57, 67 | 111, 165, 196 | not read |
| Desk, unknowns for the sums | 83, 94 | 123, 184, 193 | 98, 160, 171 |
| Crates | 39, 42 | 147, 156, 156 | not read |

- **An answer that is asked for costs more than 100 ms in 272 of 295 cases**, all named in `summary.txt`. The slowest is the desk `shared` with 6 hours needed, 9 in the budget and no lead, for the hours needed: 201 ms. Nothing gets slower where no change is asked for.
- **Against today's reader, on the queries that both read, it takes 22 ms longer** for the middle input and 49 ms at most. No input gets more than 100 ms slower. I haven't looked for the cause.
- One question took at most 8 searches.

## 6. What isn't shown

- **First unmet obligation: choices.** A query with alternatives or a `match` isn't read, as in the plain reply.
- Requests for one value are left to step M170.
- The result has to be a number, as in step M167.
- The random queries are small, so that every case could be tried. LU3's desks with 32 inputs are only in the trial of the command.

## 7. How to check it

`lake build Cleap.Tests.M171Tests` computes the replies again and stops if one changes. For the count: `lake build Cleap.Bridge.M171Client`, then `lake build` in `scripts/m171`, and `python3 scripts/m171/run.py ask DIR`, about three minutes with four processes. `python3 scripts/m171/run.py tables scripts/m171/runs.jsonl scripts/m171/times.jsonl` judges the recorded answers again in some seconds and prints `summary.txt`.
