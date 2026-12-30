# Step M191: how much a table's evidence excludes where the query has a choice, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1440.md`, M191. Tree: main 9af8c368.

**The question.** Step M184 can't explain 126 answers, since their evidence has a part for each alternative of a choice. Can the parts be explained one by one, from the table's evidence alone, and what do they exclude together? Which can't be read, and why?

**Known before this was written.** Twelve requests were asked once: `apart` 3 7 for 5 and 2, `empty` 3 for 5, `before` 6 for 4, `three` 5 and 0 for 1, `odd` 3 for 5, `sides` 3 5 for 1 and 5 3 for any, `readTwice` 3 for 1, `unreadSide` 5 3 for 1, `underOr` 5 3 for 1. After the first look a clash with the number in place is read with the value's rows first
(`clashTree`), since step M177's order doesn't come to an end where two guards push each other up.

## The requests

- **Step M184's 126 answers** with evidence for alternatives, all of them. This is the inventory: each piece of evidence is counted, whether it is read or not, with the reason.
- **New**: `apart` (opposed bounds), `empty` (an alternative without a result), `before` (a guard before the choice), `three` (three alternatives and cases), `odd` (evidence that can't be read) and step M180's `boxes` and `ride` (equations and sums). Nine inputs of 0 to 8 for each, by a fixed seed, with the numbers 0 to 9 and "any result".
- **Step M184's 220 cycles of queries without a choice**: whether the one sum that this step makes of a cycle is accepted there too. They are only counted.

## Rules

- **Stop** and tell Tim first if an explanation contradicts a result.
- **The text is read back** by `run.py`. The alternatives, their guards and the guards' places were written by hand from the definitions. Without Lean every number from 0 to 16 is tried for each unknown. Then
  - no alternative has a result that the first line excludes;
  - the first line is what the alternatives' lines have in common, and no more;
  - no alternative has a result that its own line excludes, with all its guards and with the named ones alone;
  - each guard is the one of this alternative with this number, and its place is right;
  - the cases of an alternative cover every choice of numbers once, and each is so.
- **A piece of evidence missing, or one twice**: nothing may be said.
- **An answer that can't be read** names each alternative that can't be, with one reason, and nothing is said of the query.
- Where more is true than is said, it is counted and named. That isn't a failure.
- A control: explanations that say more than the alternatives have in common, leave one out, exchange two, or take a guard's number in its alternative for its place in the query. How often the judge notices is counted.

## Time

`run.py time`, one process alone, five rounds in turn, medians: every sixth of the 126, and every 25th of the others. The explanation comes on top of the reply. Each over 100 ms is named.

One JSON line for each request is kept in `runs.jsonl`, `cycles.jsonl` and `times.jsonl`.
