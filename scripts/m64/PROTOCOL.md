# Step M64: what is compared

Written before the run that the report uses. A trial in Python came before it. It ran every order of the sets `known`, `fresh` and `wide`, showed that a division alone gains no order, and
so the way `compared` was added. The set `more` and all choices of an order were not tried before.

- **Requests:** those of step M44, from its fixed seeds: `known` (the systems of step M25, among them the 45 difficult requests without a bound), `fresh` and `wide` (2,000 each, one to three
  hidden unknowns). New: `more`, 500 systems with four or five hidden unknowns and six to nine guards, each guard with two or three unknowns, coefficients from -3 to 3 and constants from
  -6 to 6, seed 64.
- **Ways to clean the rows before each link:** `asis`, `divided` (each row divided, step M52's `norm`), `compared` (step M42's `pointwise`), `around` (compared, divided, compared).
- **Every order** of all unknowns but the first, with each way: whether it comes to the end, the peak (the most binary digits of a coefficient or constant in a row as it is made or cleaned),
  and for two of the ways the orders that one ends and the other doesn't.
- **Choices:** `written`, `rows`, `bits`, each with step M43's reach `one` (the first that can go, and no other) and `all` (after a dead end the next one). At most 10,000 links.
- **Work:** the links that are computed for the choice, also those that lead nowhere. `written` computes a link when its turn comes. The others compute one for each hidden unknown first.
- **Limit:** 200 rows, for a list as it is made.
- **Meaning:** what is left is compared only between runs that took out the same unknowns, on the points below a side of 4 (2 for `more`).
- **Checks:** Python computes each reply again with its own code and has to agree with Lean. A completed point is tried on the original guards. Where there is none, a search through the hidden
  numbers up to 6 (up to 2 for `more`) finds none.
