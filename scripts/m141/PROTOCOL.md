# Step M141: what is measured, fixed before the counted run

Brief: `doc/TASK-LEAN-AFTER-1033.md`, M141. Base: b19ded70933e805712f383c5b68402905aaaf960. No command, limit or default changes.

**The question.** Step M112 made long derivations cheaper to check, on made ones with three unknowns. Step M121 has two applications with 45 to 86 lines and up to 91 unknowns. Does another way to look lines up help there, once reading is counted too? And does a choice between the ways cost short derivations anything?

**The long requests**, step M121's recorded derivations with no line to spare: `batches` for 10, 28, 56, 84 (size 20) and 91 days, and `exams` with 5 and 7 exams. The file is checked against `scripts/m121/corpus.sha256`.

**The short ones:** the 1,469 derivations of step M23's search and every third of step M30's finder, 1,970 with 1 to 15 lines (`short.py`).

**The ways:** `list` (today's check), `tree` (the kernel makes the tree), `given` (the tree is in the evidence), `near` (the latest line first), and two choices: `length` (from 16 lines on `near`, else `list`) and `shape` (from 16 lines on: `tree` if a sum has 16 parts or more, else `near`).

**The times**, each three times in an order that rotates, compared at the median:

- parsing and elaborating the evidence as source, as a list and as a tree;
- `load`: the kernel gets the derivation and counts its lines. This is in every check;
- `store`: the kernel makes the whole tree. It is part of `tree`;
- the kernel's check by each way, the statement and its proof by `rfl`;
- once each: the same with line 0 wrong, and with the last line wrong. The kernel confirms the refusal with its line, equal in every way.

**Claims.** Every way accepts what `check` accepts, and names the same first wrong line. Any other answer ends the run.

**A way is worth proposing** if on both applications, from 45 lines on, reading and checking together get at least 10% faster, and the short ones together at most 2% slower. Every request that is 100 ms slower at the median is named.

**The public graph, separately** (`plan.py`): the plan for 40 and for 56 days through `#logic_graph`, `#logic_neg_table` and `#logic_neg_confirm`, at Lean's usual limits, and for 56 days with 400,000 heartbeats and a depth of 1,000 for the first two commands alone.

A small trial before this text showed no way ahead by more than a tenth at 20 and 24 lines, both choices about 3% slower on 40 short derivations, and the plan for 56 days confirmed with raised limits.
