# Step M221: a second search from the first one's marks, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1635.md`, M221 (PR 1702). Base: main b89a8f2a.

**The gap.** After a missed division `#logic_neg_find (changing := x)` makes a small second search. Step M210 found no safe rule to leave it out. Here the first search keeps a mark for each half: the state in which it tries its first division. The second search begins there (`findFrom`), or is left out if the marks show that it is out of steps before its first division in both halves (`outOfSteps`).

**Known before this was written.** That the result is the same is proved (`findFrom_same`, `outOfSteps_none`). 43 of the recorded questions were timed in a first look: their first halves made 3 to 12 steps before the first divisions, and the rounds up to there took about 1 to 30 per cent of the second search. Step M210's recorded answers were known. No drawn question was asked.

## Questions

- **Recorded**: every question of step M210's record that reached the second search.
- **Held out**: 200 for each of step M210's seven families, drawn by a new seed (`m221` and the family's name).

## Expected

1. The same result for every question: answer, what stopped it, steps, divisions, rounds, facts, lines and refused sums of both halves.
2. No question may be left out, because 500 steps are far more than any first half makes before its first divisions.
3. Nearly every question without a common divisor begins at the first half's mark.
4. The saving is small: less than a tenth of the second search's time in the middle, and less than 5 per cent of both searches'.

## Rules

- **Stop** and tell Tim if a result differs, or an answer would be left out.
- A solution is checked on its guards without Lean. A recorded question must have the answer that step M210 recorded.
- **Time**: one process alone, 48 questions spread evenly over both cohorts, four rounds, every other one backwards, medians. Keeping the marks is part of the time of the first search with marks, and testing them is part of the second search's. The whole is compared with the command's two searches, whose first one is faster than the study's because it checks less (step M113).
- **A recommendation for the command** only if both searches together take at least 5 per cent less time in both cohorts, and no question over 100 ms more.

## Changed after the first run

- The first run's record said of some searches that they begin at the mark of their second half, although they had an answer in their first half and no second one. That made the shares of steps wrong. `Ask.lean` now asks whether there was a second half, and all questions were asked again. No answer and no question changed.
