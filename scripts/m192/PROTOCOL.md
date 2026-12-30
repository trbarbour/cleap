# Step M192: the second change by the quick reader where it can read the query, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1440.md`, M192. Tree: main 9af8c368. The limits are the command's (`commandLimits`).

**The question.** Step M183's reader answers all 1,966 questions about a second change, but it is slower than step M172's where that one reads the query too (758 questions). Step M192 asks step M172's first wherever it applies. Are the answers the same, are they right, and what of the lost time comes back?

**Known before this was written.** Eight requests were asked once to see the texts: `shadow`, `clear`, `flat` and `cased` at 6 5 with `size := 4`, `shadow` with `size := 1` and `lid := 7`, a wrong name, and `pairUp`. Ten questions (two desks, two of `twice` and six of the new ones) were asked to see that the harness runs. There the first search did much of the reading for the next one, which is why the memory is dropped.

## The questions

- **Step M183's 1,966**, in its order, from its own program.
- **shadow**: `shadow` has a sum named `size` like the input `size`, `clear` has another name for it, and `flat` has none. The same 30 questions for each (four points, both inputs as the first, four first numbers).

## Rules

- **One wrong number, one wrong "never", or one bound where a number is known is a failure of the step.** `run.py tables` judges without Lean, as in step M183.
- **Both readers are asked on their own too.** Where step M172's reads the query, all three answers have to be the same, and step M192 has to have used that reader. Elsewhere it has to have used the other one.
- **The record** of step M183: the same answers.
- **Written again** with the first change in it, the installed command has to say the same in the same words, but for "with x = b: " and the remark on equal distances.
- `shadow`, `clear` and `flat` have to say the same.
- A control: each right answer for another first number. How often the judge notices is counted.

## Time

`run.py time`, one process alone, five rounds. The three searches take turns to go first, and before each one Lean's memory of earlier reductions is dropped, so that none is helped by another. (Step M183 didn't do this.) The 86 questions that step M183 timed, with the 18 about the six large desks one by one, and every eighth of `shadow`. The median of each. Each question where step M192 is more than 100 ms slower than one of the two readers is named.

One JSON line for each question is kept in `runs.jsonl` and in `times.jsonl`.
