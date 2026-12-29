# Step M171: how an input has to change where the query names its sums, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1314.md`, M171. Tree: main 5a3df3da. The limits are the command's (`commandLimits`: 1,024 bits for the last sum, 128 before it).

**The question.** `#logic_neg_find (changing := x)` says how a named input has to change, but not for a query that gives names to sums or whose result adds more than two numbers. Step M171 opens the input in step M163's reader, where a name is one coefficient for each unknown. Are the answers right there, does it matter how a total is written, and what does it cost?

**Known before this was written.** Eight queries of `Cleap/Bridge/M171Client.lean` were asked once or not at all. None of the generated queries was.

## The requests

Any result, and where there is none, every public input in both directions.

- **LU7**: `named` and `direct` of step LU7's session, with 7 to 11 hours needed on Monday.
- **desk**: one desk in three forms, at 40 points (need, budget, lead) each. `shared` names its totals and uses the names in several guards, `written` has the sums written out, and `explicit` has an unknown with an equation for each total.
- **crates**: `size` has to be 6, 12 or 18, from 0 to 21. So a smaller and a larger number can both have a result, with gaps between them. **odd**: no number helps.
- **random**: 40 queries, seed 171, each with 2 or 3 unknowns up to 3, 2 or 3 names built on each other, and 3 or 4 guards. Some name is used in two guards or more. Each in the three forms, at two points without a result and one with.
- **steps**: 10 queries whose first input has to be one of a few numbers with gaps, in the same way.

## How the answers are judged

`run.py tables` tries **all** values of the unknowns without Lean, for every number of the input from 0 to 120. No guard of these queries can change beyond 120 (`settled` checks it for each), so `never` is judged fully.

- Every direction has to end as `exactly` with the right number, or as `never` where that is right. **One wrong number or one wrong `never` is a failure of the step.** A bound, an undecided or an unread one is counted and is a miss.
- The three forms of one query at one point have to say the same.
- Where the command reads the query today, its words have to be the same.

## Time

`run.py time`, one process alone: LU7, desk and crates, five rounds of the plain reply, this reader and the command's reader where it applies, in turn. The median of each. No threshold for the new requests, since nothing is slower unless it is asked for. **For the queries that the command reads today, a request whose median gets more than 100 ms slower is named.**

One JSON line for each request is kept in `runs.jsonl` and in `times.jsonl`.
