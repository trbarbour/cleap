# Step M78: what is compared

Written before the run that the report uses, and after a trial in Python on 300 to 700 systems of each set below. In that trial the new comparison ended more orders. I chose there which of two rows
stays if they say the same, and I left out a further rounding that made hardly any difference.

- **Requests:** those of step M35, from its fixed seeds (`scripts/m35/cases.py`): the 45 difficult requests and the 13 with bounds in `known`, 2,000 in each of `fresh`, `unit` and `sparse`,
  1,000 in `difference`.
- **The same requests changed:** the rows in another order, each times a factor from 1 to 3, and the first one once more at the end. The factors and orders come from a fixed seed. A row without
  coefficients keeps its constant.
- **Orders:** every order of all unknowns but the first. No order is searched for.
- **Cleaners:** `pointwise` (step M42), `around` (step M52), `same` (divided, then only rows with the same coefficients are compared), `scaled` (step M78).
- **Limit:** 200 rows, for a list as it is made. Lower limits are read off the numbers of rows.
- **Measures:** orders and requests that end, apart for systems with and without a solution; orders that one cleaner ends and another doesn't; the most rows made, the most left and the
  sum of those left, in the orders that `around` and `scaled` both end; orders where the changed request gives another answer.
- **Cost:** the compiled driver, all orders of a set, five times, each cleaner in turn. The median is reported. Nothing else runs on the machine.
- **Checks:** Python computes each reply again with its own code and has to agree with Lean. Two cleaners that end have to allow the same values of the first unknown.

**Added after the run:** the count of refused orders where the only row left is one that no numbers satisfy.
