# Step M56: what is compared

Written after one trial run, which found a fault in a check of `scaling.py`, and before the run that the report uses. The sets, factors and seeds are those of the trial. Since it, unused lines are left out of a
derivation (`tidy`).

- **Requests:** step M30's `known` (1,773), `fresh` (10,000) and `wide` (2,000), from its fixed seeds. `factor` is the first 2,000 of `fresh` with each guard times 1, 2, 3, 6 or 10, and `large` the same times 1, 10, 100 or
  1,000. The constant of a multiple is moved by less than the factor, so whole numbers see no difference.
- **Queries:** every query of this tree that has a graph, from the compiled tree. Only their rows are counted.
- **Ways:** `plain` is step M30's finder with its own limits (8 rounds, 1,000 simplex steps, 60 facts). `scaled` is the same on the divided rows, with the reply turned into one about the original rows.
- **Not run:** `plain` on `large`. Its number of divisions grows with the factor, and it has no limit there. Only the estimate is given.
- **Measures:** rows that change, and those whose constant is rounded; bits of coefficients and constants, before and after; the divisions that one round tries on the input (the largest coefficient less 1, summed over
  the rows); replies, rounds, simplex steps, facts; lines of a derivation, with the bits of its numbers.
- **Checks:** each derivation is worked out again in Python on the original rows, and each point is put into them. The two ways never contradict each other. On `factor` and `large` the finder does the same as on `fresh`,
  apart from requests with a row without coefficients.
- **Not measured:** time.
