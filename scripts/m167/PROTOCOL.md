# Step M167: the repair of one chosen input, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1258.md`, M167. Tree: main be9e3a71, whose `#logic_neg_find` has the limits 1,024, 128 and 256 bits. Those are used here.

**The question.** Step M157 opens an input after the search. So an input whose guard the search divides gets no amount. Here the input is chosen first and the search runs with it open. For how many inputs does that say how they have to change, and what does it cost?

**Known before this was written.** Both desks of step M157 (Wednesday needs 10; a budget of 49), the shifts with (need, budget) = (7, 18) and (9, 20), and the parity query, each for one to four inputs. LU3's desks at scale 1 were tried while the scripts were written. No other generated request was asked in this way.

## What is asked

`m167_ask` of `Repairs.lean` runs the command's fast way. Where it says no, `M167Seek.repair` runs for **every public input in both directions**, up from today's number and down. The kernel checks each statement `Answer.Means`. An input and a direction end as

- `exactly`: the nearest number with a result, with a plan there,
- `never`: no number in this direction has a result,
- `atLeast`: a bound without a plan, or `stopped`, with the bound that was proved until then,
- `fault`: something was refused. One is a failure of the step.

The derivation is also looked for with step M157's limits, 1,024 bits for every sum. Where the two differ, step M157's bounds are worked out from the one with the command's limits.

## The requests

Those of `scripts/m157/run.py`, by the same program and seed: LU3's desks at scale 1 and 4, LU1's weeks at scale 1, 4 and 60, the **60 new desks and 60 new weeks**, and the random `systems` and `halves`, 60 each. And **shifts**: all needs from 1 to 12 with all budgets from 0 to 30 that are too small, 210 requests.

Step M157's `places` are left out: they have no list of inputs to judge by.

## How the answers are judged

`run.py tables` counts plans without Lean.

- **`exactly n`**: there is a result at `n`, and none from today's number up to right before `n`. At most the last 200 numbers are tried. For systems and halves only points up to 40 are known, so there it can refute but not confirm.
- **`never`**: no result at the next 60 numbers in this direction.
- **Against step M157's record** (`scripts/m157/runs.jsonl`): `exactly` has to be the same number. A bound has to be kept: the new number is at the bound or beyond, or `never`. `never` stays `never`.
- One contradiction is a failure of the step.
- **Wanted**: at least 95% of the inputs and directions of the new desks and new weeks end as `exactly` or `never`.
- **Coverage by input**: for each group, for how many inputs step M157 gave an amount, and for how many this gives one, and how the ones that were withheld for a division end now.

## Time

`m167_time`, one process at a time after everything else: for each new desk the budget, and for each new week Ada's hours, five rounds of the plain fast way, the repair upwards and the repair downwards, in turn. The median of each. No threshold: nothing is slower unless it is asked for.

One JSON line for each request is kept in `runs.jsonl`, and in `times.jsonl`.

## Changes after the runs

- **The time mode's name for Ada's hours.** The committed program looked for an input `ada` in a week, whose name is `adaWeek`, and stopped before anything was asked. It is corrected. The protocol had said that one new desk and one new week were tried for the time. They weren't, for this reason, and the sentence is gone.
- **The list of slow repairs.** `tables` also names every repair that takes more than 100 ms. This was added after the times were recorded.
