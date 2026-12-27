# Step LU3: a roster for three people over four days, fixed before any of it was run

Brief: `doc/TASK-LEAN-AFTER-1033.md`, LU3. This file was committed before the client was written. Changes after that are listed at the end, with their reason.

## The problem

Ada, Ben and Cyn cover a desk from Monday to Thursday. Each day needs its own number of hours. Each person is free for so many hours a day and works at most so many hours in all. Ada's hour costs 3,
Ben's and Cyn's cost 2, and there is a budget. Some assignments are fixed. The budget makes this another kind of problem than the week of step LU1, whose constraints formed a network.

| | Mon | Tue | Wed | Thu | in all |
| --- | --- | --- | --- | --- | --- |
| needed | 6 | 4 | 7 | 5 | |
| Ada | up to 4 | up to 3 | up to 4 | up to 2 | up to 9 |
| Ben | up to 3 | away | **exactly 3** | up to 4 | up to 8 |
| Cyn | up to 2 | up to 4 | up to 3 | up to 2 | up to 8 |

The budget is 52.

## Changes to it

For development, free to look at: Cyn away on Tuesday (D1), Wednesday needs 10 (D2), a budget of 49 (D3), Ada at least 2 hours on Thursday (D4).

**Kept back**, and asked once, after the client's file is committed: Ben away on Thursday (H1), Monday needs 9 (H2), a budget of 50 (H3), Cyn away on Monday (H4), Ben's Wednesday fixed at 2 hours with Cyn at most 6 in all (H5).

## What is asked

1. The base and the nine changes, with all hours and the budget times 1 and times 4, by `#logic_neg_find` and by `#logic_neg_show`.
2. A particular value: can Ada have 0, 2 or 4 hours on Monday? Can she have 7, or 9, in all?
3. A plan besides the one that was shown: by choices inside a query as in step LU1, and by whatever other way the client offers.
4. The same query with a table that leaves out the rule for guards that clash.
5. A choice after guards without brackets, beside the one with brackets.

## How answers are judged

- `check.py` counts the plans' totals day by day in Python, without Lean, and says whether there is a plan. **Every yes or no of the commands must agree.**
- Every plan that is shown is put into the constraints again, by the same script.
- For each "no", the guards that are named must have no solution by themselves (the script drops all others), and I read whether they tell the user what to change.
- Times are of whole commands, one run each. A difference under 100 ms isn't reported.

## What is written down

Lines and names that a user writes beyond stating the problem, each place where the problem has to be repeated, and each refusal or message that misled. A warning and a named preset are written in prose
only. No command, default or guide changes in this step.

## Changes after the runs

- `Desk.input` passes the 32 inputs by name and no longer by position, since names turned out to work already. It is the same term, so nothing was run again for it.
- Raised limits are an addition: two questions whose own message asks for a higher recursion depth, asked again with it.
