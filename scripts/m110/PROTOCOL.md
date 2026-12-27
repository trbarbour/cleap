# Step M110: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-928.md`, M110. Tree: aa683e36 with `Cleap/Bridge/M110Over.lean`. No request had been made when this was written.

**The question:** the proofs say how long the first number over a limit can be. How long is it in runs that aren't made for this, and how often does step M57's bound stop a run in which
no number over the limit would have stayed?

**The requests:** `cases.py DIR 1100`, 1,500 for each set: `short` with coefficients of up to 8 binary digits, `long` with up to 32, `wide` with up to 8 digits and more unknowns and guards.
Constants have up to 3 digits more. A quarter of the guards are equations, as two rows with reversed signs.

**The runs:** the first round of step M30's finder up to the bounds of all unknowns, without its divisions, 1,000 steps at most. The divisions are left out because the finder would try each
number up to the largest coefficient. For each step: the length of the table, the denominator, the longest number before and after the division, the new table, and step M57's bound.

**The limits** are 2, 4 and 8 times the length of the coefficients.

**The measures**, for each set and limit:

1. Runs with a step after which the table is over the limit. For the first such step the longest number that it made and the longest that stayed, both against the limit `L`: how many
   have more than `2L` digits, and how many reach `2L + 1`.
2. Runs that step M57's bound would stop, and among them those without a step as in 1.
3. Each step is checked against the theorems: at most `2d + 1` digits, and at most `2d + 1` less those of the denominator but one afterwards.

These are counts, so no time is measured. No rule depends on them.

**Corrected after the first run**, when a review showed two mistakes of the program. The requests, limits and measures are the same.

- The program went on to the bounds when the first corner was already a solution. The finder ends there, and so does the program now.
- Step M57's finder also checks each comparison of ratios. These are written and counted now, for measure 2. Measures 1 and 3 are about steps, as before, and a comparison is checked against its own
  theorem, `2d` digits.
