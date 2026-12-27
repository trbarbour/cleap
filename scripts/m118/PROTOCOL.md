# Step M118: counting points kept and lost by dividing the guards

Fixed before the counted run. The seeds from 1,000,000 on were never looked at while the step was designed. The search for the pattern used the seeds below 20,000 and systems of the same kind.

**Question.** `M118Lost` proves a family of lost points. How general are its two reasons: a constant that has to be rounded, and the place of the rounded row among the names?

**Requests.** 20,000 random systems for each of two sets, seeds 1,000,000 to 1,019,999. A system has 2 or 3 unknowns and 2 to 4 rows `cs · y + k ≤ 0`. A row is a factor from 1 to 5, times coefficients from -4 to 4.

- `any`: the constant is a number from -15 to 15.
- `exact`: the constant is the factor times such a number, and a system counts only if the common divisor of each row's coefficients divides its constant. (A common divisor can be larger than the factor.)

**Finder.** Step M46's, with its usual limits and 100,000 divisors, so that no divisor is missed. Baseline: the guards as they are. Compared: the guards divided as step M56 does it (`scaled`), once with 8 rounds and once with 1. Then with 8 rounds the divided guards in another order: those that had no common divisor first, then the others, each part in its order (`late`).

**Counted.** Requests with a point on both sides, only from the original, only from the divided guards, and with two different points. No exclusion may stand against a point: the program stops with an error then.

**Expected before the run.** (1) `exact` with one round: no difference at all in the points, because every choice of the simplex method compares signs, or fractions that a positive factor of a row doesn't change. A single difference refutes this. (2) `exact` with 8 rounds: some points are lost, through the cuts of later rounds. (3) `late` recovers some of the lost points, and not all.

**Command.** `lake build Cleap.Bridge.M56Scale Cleap.Bridge.M46Allow && lake env lean scripts/m118/Count.lean`. It uses no clock and gives the same numbers each time.
