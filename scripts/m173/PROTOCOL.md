# Step M173: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-1314.md`, M173. Tree: 5a3df3da with `Cleap/Bridge/M173Refute.lean`.

**What was known when this was written.** The theory was proved. A trial had answered every 25th request of the sets `fresh`, `mixed`, `later` and `coarse`, about 1,270, in several rounds, and **the ways and their settings were chosen by it**: `tidy` beside
`plain`, three passes of `seen`, and the way `sum`, which was added when step M30's finder turned out to find every missed case as one line. In the trial `tidy`, M30 and the command's finder found all the candidates.
The set `strange` had not been run by any way.

**The question:** step M53 stops at a condition on remainders, because it keeps an exact relation. Where only "no solution" is wanted, can the search go on without the condition? What does it find, what does it cost where there is a solution,
and is it better than the finders that exist?

## The requests

The rows of each moment of step M169's kind `edit`, in its ten sets: 76,211. **And the set `strange`** (seed 173, 3 to 7 unknowns, 6 to 12 rows, coefficients up to 7), made for this step: 8,500.

**What is true** is asked from outside, by step M169's `truth.py`: a solution, which is checked, or Z3's word that there is none, in whole numbers or in fractions too. Z3 isn't part of any proof. **A candidate** is a request where step M53 stops at a
condition on remainders and no solution exists in fractions either. Step M169 counted 21,008 in its ten sets. **569** more have none in whole numbers only: the controls.

## The ways

Each answers from the rows, with the same limit of 200 rows where step M53 is used. Each contradiction comes with a derivation that step M23's check has accepted, inside the time.

| Way | What it does |
| --- | --- |
| **`fresh`** | step M53 and step M160's derivation: today's answer |
| **`plain`** | the same, and past a condition on remainders, or where all is out and nothing shows: plain sums of the rows that are left, all unknowns out, the first one too |
| **`tidy`** | the same, with the cheapest unknown next, and without rows that follow from one other |
| **`direct`** | `tidy` from the original rows, without step M53 |
| **`m30`** | step M30's finder with its own limits: 8 rounds, 1,000 pivots, 60 facts |
| **`bounded`** | the search of `#logic_neg_find` with the command's limits |
| **`sum`** | only the first question of step M30's finder: is there one sum of rows that can't hold? Up to 1,000 pivots |
| **`look, …`** | first three quick passes for a solution. If one is seen the way stops, and says nothing. So `fresh`, `tidy`, `m30`, `bounded`, `sum`, and `both`: step M53, then `sum` if nothing shows |

**The limits aren't the same in kind.** Step M53 and the sums have a limit of rows, the finders one of pivots, facts and rounds. `m30` and `bounded` also look for contradictions in whole numbers, and for a solution that they give; the others don't.

The time is the median of five, with the ways in turn, on a machine that does nothing else. The small objects are counted apart.

## The rules

On the ten sets together, and again on `strange` alone:

- **T1, the target:** at least half of the candidates (10,504 of the 21,008) get a derivation. For `tidy`, `look, tidy`, `sum`, `look, sum` and `look, both`.
- **T2, the ceiling:** the total time where there is a solution is at most 1.10 of `fresh`. For the same five.
- **T3, a harder one:** `look, tidy` takes at most 1.10 of `look, fresh` there. *I expect it to fail: the trial says about 2.7. The quick look is what pays in T2, not the new search.*
- **T4, tails:** no request loses 100 ms against `fresh`. The 95th and 99th percentile and the largest loss are reported for each way.
- **T5:** each derivation has at most 64 bits. One that the check refuses ends the run.
- **T6, against M30:** `look, tidy` finds at least 99% of what M30 finds, and takes at most as long as `look, m30` on everything. *I expect the second to fail.*
- **T7, the choice:** of `look, tidy`, `look, m30`, `look, bounded`, `look, sum` and `look, both`, those that meet T1 and T2 on the ten sets; of them the one that takes the least time on everything there. It is recommended for further experiments only if it meets
  T1, T2 and T4 on `strange` too.
- **T8, nothing lost:** no contradiction that `fresh` shows is missed. It is proved for `tidy` and `look, both`. For the others it is counted, and if the choice misses any, the report says so beside it.
- **R0:** two runs give the same answers, work and objects, and the ratios of T2, T3 and T6 in each set differ by at most 0.05.

Reported without a rule: the controls; the recoveries that M30 or the command's finder also has, and those of one way alone; how each way stops; the rows that the sums make and those that `tidy` leaves out; the size of the derivations.
**No command is changed.** Whether one should be is a question for Tim.

**Afterwards, after both runs:** `candidates.py` and `Replay.lean` give the kernel each derivation of `tidy` and `sum` for a candidate, by itself. There was no rule for it. In the runs the compiled check accepted them.

**Afterwards, from the review of the pull request:** in the first two runs the ways `fresh`, `plain`, `tidy`, `direct` and the first half of `both` didn't run the check inside the time, although it says so above: their type has a proof that the check accepts, and
a compiled proof does nothing. `checked` in `Measure.lean` runs it, and both runs were made again. Nothing else was changed. The records are those of the new runs.
