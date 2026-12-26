# Report: step M52 (rows divided by their common divisor, and then compared)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-654.md`, M52 (PR 692) · base: 790d90c, Lean 4.36.0 · definitions and proofs: `Cleap/Bridge/M52Norm.lean` · tests: `M52Tests.lean` · measurement: `scripts/m52` · trace: `doc/trace/M52.md`

**Dividing each row by the greatest common divisor of its coefficients, before rows are compared, keeps all solutions and the hidden numbers. Of the 45 difficult requests 9 then have an order that ends, where step M42's `pointwise` has 5. With a comparison before the division as well it is 11. The compiled driver takes three to five times as long, a few millionths of a second more for an order.**

- **No order that step M35 ends is lost** (`run_of_run`, proved for every cleaner here).
- **An order that `pointwise` ends can be lost.** A division can make a row weaker in that comparison. This happened in 2 of 197,382 orders, and in 1 with the comparison before it.
- **Rows and numbers don't get smaller** in the orders that ended already. The gain is only that fewer orders are refused.
- **This is a normal form for a row, and not for a set of solutions** (section 4).

No rule, table, solver or default is changed here.

## 1. What is proved

| Statement | Theorem |
| --- | --- |
| The divided row has the same natural solutions. The constant is rounded up, with its sign, as in step M23 | `norm_iff` |
| A second division changes nothing | `norm_idem` |
| A row and a positive multiple of it have the same normal form, where some coefficient isn't 0 | `norm_scale` |
| Each coefficient is divided by one positive number and keeps its sign, so no inequality is turned round | `norm_sign` |
| **All coefficients 0**: the row stays as it is, and its constant alone says whether it can hold | `norm_zero` |
| The last rows hold for some visible numbers exactly when hidden numbers complete them, for the original rows | `run_iff` |
| The hidden numbers that are put back are those of step M35, where both end | `run_lift_same` |
| Where step M35's driver ends, this one ends, with no more rows after any link | `run_of_run` |

The last one rests on a small fact: **a row that an elimination uses has the coefficient 1 or -1, so it is in normal form already** (`norm_unit`). Only rows that pass through unused are divided.

**The design.** Step M42's chains can only leave rows out. So here a `Cleaner` is any function on lists of rows with two proofs: the solutions stay, and each row that is left is an old one, as it was or divided. A cleaner without them can't be written down. The three that are used:

| | First | Then | Then |
| --- | --- | --- | --- |
| `ofRule` | compare (step M42) | | |
| `normal` | divide | compare | |
| `around` | compare | divide | compare |

**Rows without coefficients.** I also considered making every impossible one `1 ≤ 0`. It would save bits and would be a smaller target for the comparison, as a larger constant covers more rows. Leaving them is simpler and loses nothing.

## 2. The 45 difficult requests

All orders of all unknowns but the first, with a limit of 200 rows. `scripts/m52/PROTOCOL.md` was fixed before the run.

| | Step M35 | `simple` | `pointwise` | `normal` | `around` |
| --- | --- | --- | --- | --- | --- |
| Requests with an order that ends | 4 | 4 | 5 | **9** | **11** |
| Orders that end, of 270 | 17 | 17 | 21 | 37 | 41 |
| Refused for a coefficient | 253 | 253 | 249 | 233 | 229 |

- In the 21 orders that `pointwise` and `normal` both end, the most rows made (6), the most left (6), the rows at the end (1) and the most bits (5) are the same.
- Of step M25's 13 other requests, which have bounds, 2 now have an order that ends. Before it was none.
- 34 of the 45 stay refused. REPORT-M42 has a way that combines rows as well, in Python only, and reaches 15.

## 3. The larger sets

| Orders that end | All | `simple` | `pointwise` | `normal` | `around` |
| --- | --- | --- | --- | --- | --- |
| Fresh, coefficients up to 2 | 20,854 | 118 | 237 | 793 | 955 |
| Coefficients up to 1 | 21,544 | 7,357 | 11,061 | 12,823 | 12,869 |
| Sparse | 103,728 | 50,980 | 71,807 | 79,830 | 79,981 |
| Differences | 50,994 | 50,994 | 50,994 | 50,994 | 50,994 |

**Size.** In the orders that both end, `normal` makes as many rows as `pointwise` (sparse: median 7, most 21 against 22) and leaves fewer at the end at most (3 against 6). The most bits are the same in every set, 5 at most. These systems have small numbers, so that says little about large ones.

**Cost.** All orders of a set, compiled, median of five runs, in milliseconds:

| | Step M35 | `simple` | `pointwise` | `normal` | `around` |
| --- | --- | --- | --- | --- | --- |
| The 45 and the 13 | 0.09 | 0.29 | 0.21 | 0.95 | 0.92 |
| Fresh | 6.6 | 29 | 17 | 93 | 88 |
| Coefficients up to 1 | 42 | 112 | 55 | 196 | 178 |
| Sparse | 341 | 985 | 397 | 1,572 | 1,424 |
| Differences | 183 | 397 | 230 | 852 | 825 |

- For the sparse set that is 15 millionths of a second for an order, against 4.
- **`around` is a little faster than `normal`**, since it divides fewer rows, and it ends more orders.
- `simple` is slower than `pointwise`, though it compares less. It decides whether two lists are equal, and `pointwise` stops at the first coefficient that is too large.
- An order that ends does more work than one that is refused early. So part of the cost is the gain.

Times are from one machine with four cores (a cloud container), with nothing else running. Everything else is the same in each run.

## 4. What the normal form doesn't say

| Example | What it shows | Test |
| --- | --- | --- |
| `0 ≤ x` and `0 ≤ x + 1` | two rows in normal form with the same natural solutions | `row_not_set` |
| `x ≤ y`, `y ≤ z`, with and without `x ≤ z` | two lists that no cleaner here changes, with the same solutions | `lists_not_sets` |
| `2x ≤ 2`, `2y ≤ 2` in both orders | the lists that are left differ in their order | `order_left` |

So equal results show equal solutions, and different results show nothing.

## 5. Controls

| Control | Result | Test |
| --- | --- | --- |
| Constants of both signs | `2x ≤ 3` becomes `x ≤ 1`, and `3 ≤ 2x` becomes `2 ≤ x` | `constants` |
| Rounded down instead | a number is let in that the row excludes, for both signs | `rounded_down` |
| `2x ≤ 3` with `3 ≤ 2x` | both stay, as `x ≤ 1` and `2 ≤ x`. No fraction satisfies them any more | `incompatible` |
| Three multiples of one row | one is left. `pointwise` alone keeps all three | `duplicate_normals` |
| A divisor that isn't common | solutions would be lost, so nothing is divided | `not_common` |
| `4 ≤ 0`, `-4 ≤ 0` | the first stays with its constant, the second goes | `contradiction` |
| **A division that spoils a comparison** | `3 ≤ 2a` covers `3 ≤ 2a + 3t`. Divided, it is `2 ≤ a` and doesn't, and the 3 stops the driver | `spoiled_stops` |
| The same after a comparison | request `M:80` of step M35: `pointwise` ends, `around` doesn't | `eighty_stops` |

The last two could be avoided by comparing up to a positive factor. That is a combination of one row, which step M54 looks at.

## 6. Recommendation

- **P1. Where step M35's chains are used, use `around` with `pointwise`.** It ends the most orders and is no slower than `normal`. No claim changes.
- **P2. Don't expect smaller rows from it.** Where the driver ends already and time matters, `pointwise` alone is enough.

These are for the next design round. Nothing is adopted.

## 7. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M52Tests`; `scripts/m52/run.sh DIR` (three minutes after `lake build`).

**Checks of the runs:** Python computes each of the 986,910 replies again with its own code, and all agree: the reason, the numbers of rows, the last rows and the completed point. Two ways that end always allow the same values of the first unknown.

**Run locally**, all with exit code 0, on Lean 4.36.0, with main 33310d4 merged: `lake build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the seven `scripts/check-*.sh`, and `mypy --strict` on the new script. Left to CI: `scripts/test-checks.sh`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M52Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and every example of `M52Tests`. **Finite checks, not proofs:** sections 2 and 3, on generated systems. They say nothing of real queries.

**Open:** systems with large numbers, where a division could save bits.
