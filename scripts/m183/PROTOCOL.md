# Step M183: a second change under a first one, where the query names its sums, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1379.md`, M183. Tree: main 792233c3. The limits are the command's (`commandLimits`).

**The question.** In step M172 the user names one change, and Claude says how another input has to change then. That reads plain lists of guards. Step M183 does it with step M171's reader, so also where a query names its sums. Are the answers right, are they those of step M172 where that reads the query, are they
what the user would get by writing the request again, and what does it cost?

**Known before this was written.** 13 questions about the queries of `Cleap/Bridge/M183Client.lean` were asked once to see the texts. `seesaw` was changed after that, since both inputs played the same part. None of the questions below about steps M171 and M172 was asked with the new reader.

## The questions

Today's request has no result in any of them.

- **M172**: all 510 questions of step M172's record: six desks that no single input can repair, and boxes under a lid.
- **desk**: step M171's desk in three forms (`shared` with names for sums, `written` out, `explicit` unknowns), at 5 points without a result. The first change is any of the three inputs, to 1 or 3 more, or 1 or 2 less. The second is each of the other two.
- **random, steps**: step M171's 50 generated queries at their two points without a result. In the form `shared` each of the two inputs is changed first, to two numbers from 0 to 12, drawn with seed 183. In the other two forms the first of these numbers only.
- **twice** (an input used in two names, twice in one), **cancels** (an input that cancels out inside of names), **seesaw** (two inputs with equal numbers), **shift** (hours and money), **crates** (gaps, and two numbers equally near): every pair of inputs, four first numbers, at 4 to 6 points.

## How the answers are judged

`run.py tables` tries every case without Lean. A number is right if there is a result at it and none nearer in its direction. `never` is tried up to 120, or for the next 60 numbers with step M172's questions, as there. Beyond that no guard changes (`settled` checks it for the generated queries).

- **One wrong number, one wrong `never`, or one bound where a number is known is a failure of the step.**
- **M172's record**: the two directions have to be the recorded ones, and the same as step M172's reader says now.
- **The request written again** with the first change in it is asked by the reader of the installed `#logic_neg_find (changing := …)`. It has to say the same, and the line has to be the same, but for "with x = b: " before it and the remark on equal distances after it.
- **The three forms** of one query have to say the same.
- A control: the judge also gets each right answer for the other first number, or for the other input. How often it notices is counted. Where the truth is the same there is nothing to notice.

## Time

`run.py time`, one process alone, five rounds in turn: the new reader, step M172's where it reads the query, and the whole reply for the request written again. The questions that step M172 timed, and every tenth of the others of `desk`, `twice`, `shift` and `crates`. The median of each. Each question whose median is more than 100 ms slower
than step M172's is named.

One JSON line for each question is kept in `runs.jsonl` and in `times.jsonl`.

## Changed after the run

The judge tried numbers up to 120 for `shift` too. But there the second input can be money, and 8 to 12 hours cost more than that, so it called seven right answers wrong (11 hours: 5·15 + 6·20 = 195). It tries up to 400 now, since 12 hours cost 215. No question, answer or other rule was changed. The first run of all lost its
answers to a mistake in `run.py` (it stopped before the record was written). Nothing of it was used.
