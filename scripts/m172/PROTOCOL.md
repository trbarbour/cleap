# Step M172: how a second input has to change once a first one is changed, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1314.md`, M172. Tree: main 5a3df3da. The limits are the command's (`commandLimits`: 1,024 bits for the last sum, 128 before it).

**The question.** Six of step M167's new desks have no plan for any number of any single input. If the user fixes a change of one input, how does another have to change? Is that the answer that the user would get by writing the request again, and what does it cost?

**Known before this was written.** Nine questions of `#logic_m172` were tried, five of them about the desks 428 and 472 and three about boxes. The places where a pair helps were counted without Lean, to choose the questions.

## The questions

Today's request has no result in any of them.

- **The six desks** (424, 427, 428, 439, 452 and 472 of step M167's record). The first change is any of the 32 inputs, to 0, or 1 or 2 less, or 1, 2 or 4 more. **Every pair for which some number of the second input helps is asked**, and 20 for each desk, drawn with seed 172, for which none does.
- **boxes**: `size = 6x + lid`, `x` from 1 to 3 and a lid of at most 4. The first change is the lid, from 0 to 6, and the second input the size, from 0 to 20. Or the first is the size, from 0 to 22, and the second the lid, from 0 to 6. Here two numbers can
  be equally near, and some first changes are enough alone.

## How the answers are judged

`run.py tables` counts plans without Lean. A number is right if there is a plan at it and none nearer in its direction. `never` is tried for the next 60 numbers. That is beyond every bound of these queries.

- **One wrong number, one wrong `never`, or one bound where a number is known is a failure of the step.**
- **The request written again** with the first change in it is asked by the installed `#logic_neg_find (changing := …)`. It has to say the same.

## Time

`run.py time`, one process alone, five rounds in turn: the second change from today's request, and the whole reply for the request written again. Three questions for each desk and every twentieth about boxes. The median of each. No threshold, since nothing is slower unless it is asked for.

One JSON line for each question is kept in `runs.jsonl` and in `times.jsonl`.
