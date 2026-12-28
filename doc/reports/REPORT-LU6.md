# Report: step LU6 (a tutorial that someone can try today)

28 December 2026 · brief: `doc/TASK-LEAN-AFTER-1201.md`, LU6 · base: main 9a0837b0, Lean 4.36.0 · trace: `doc/trace/LU6.md`

**[`scripts/lu6/TRY.md`](../../scripts/lu6/TRY.md) can be given to a reader now.** It leads from a clean checkout to a plan, an impossible day, Ada's 7 and 9 hours, the three kinds of no, and the brackets around a choice. An exercise with [answers apart](../../scripts/lu6/ANSWERS.md) follows. All 12 printed replies are what Lean says.

## 1. What is in it

- The desk of step LU5 with one change: a rule `atom!(aMon + aTue = total)` names Ada's hours in all, and `total` is the result. So one query answers "is there a plan?" and "can Ada work 7 hours, or 9?".
- **Open, excluded and no result** come from the same desk. `#logic_neg_find` excludes 9 hours, while `#logic_neg_show` leaves the same question unanswered, since the table has no rule for it.
- **The brackets.** The two readings stand side by side in one file, so nothing has to be edited. Lean warns about the wrong one, and its plan uses Ben on the day he is away.
- **The exercise** is another problem, a club's tickets. It needs a product, a total and all three kinds of reply but the open one.

Since step M143A a total can also be asked without its own unknown. The tutorial keeps the explicit rule, as the brief asks: it shows the total in the plan by its name.

## 2. How it is checked

- `check.py replies` runs all blocks in the printed order in one shell and looks for each printed reply after the block that it follows. A changed number in a reply was reported.
- `check.py plans` answers the same questions without Lean, by trying all plans.
- **Rehearsal from nothing**, in a fresh clone with Lean already on the machine: clone 3 s, build 287 s on four cores, all blocks 16 s. `scripts/lu6` was copied in, as it wasn't in main yet.
- `check.py patch` makes the change to `doc/TUTORIAL.md`, a section 5 before "Where to go next". It applied to the fresh clone. The patch is made from `TRY.md`, so it isn't kept in git. It takes the place of `scripts/lu5/tutorial.patch`, whose section 5 it extends.

## 3. What this doesn't show

- **No person has tried it.** I wrote it and know the code. Where a reader stops, and for how long, isn't known. A first reader's run should be recorded in a section of its own, apart from this rehearsal.
- "Half an hour" in the title is a guess.
- Installing Lean isn't part of the rehearsal.

**Next:** one person who doesn't know CLeaP tries `TRY.md` and writes down each place where they stop. Then the patch goes into the tutorial.
