# Step M52: what is compared

Written before the run that the report uses. A short trial in Python on 600 requests of each set came before it and showed that `around` is worth a column.

- **Requests:** those of step M35, from its fixed seeds (`scripts/m35/cases.py`): the 45 difficult requests and the 13 with bounds in `known`, 2,000 in each of `fresh`, `unit` and `sparse`, 1,000 in `difference`.
- **Orders:** every order of all unknowns but the first. Each way gets the same orders.
- **Ways:** `plain` (step M35), `simple` and `pointwise` (step M42), `normal` and `around` (step M52, both with `pointwise`).
- **Limit:** 200 rows, for a list as it is made.
- **Measures:** orders and requests that end; refusals by reason; for the orders that end with `pointwise` and with `normal`, the most rows made and left at any moment, and the most bits of a
  coefficient or constant; orders that one way ends and another doesn't.
- **Cost:** the compiled driver, all orders of a set, five times, each way in turn. The median is reported. Nothing else runs on the machine.
- **Checks:** Python computes each reply again with its own code and has to agree with Lean. Two ways that end have to allow the same values of the first unknown. Where `plain` ends, every way ends
  with the same completed point (`run_of_run`, `run_lift_same`).
