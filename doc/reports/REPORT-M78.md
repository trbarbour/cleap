# Report: step M78 (rows compared whatever positive factor they carry)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-754.md`, M78 (PR 811) · base: main ebae4568, Lean 4.36.0 · definitions and proofs: `Cleap/Bridge/M78Compare.lean` · tests: `M78Tests.lean` · measurement: `scripts/m78` · trace: `doc/trace/M78.md`

**If rows may be multiplied by a positive number before they are compared, more rows can be left out and more orders of elimination come to the end.** Of the 45 difficult requests 15 now have an order that ends. With step M52's best cleaner, `around`, it was 11.

- **A division no longer spoils a comparison.** Both of step M52's examples of this come to the end.
- **The order of the rows, repetitions and positive factors no longer matter.** This is proved for whole chains, with the limit on rows (`run_same_rows`).
- **Most of the additional orders belong to systems without a solution.** For systems with one the gain is smaller: 2% in the sparse set, 27% in the fresh one.
- **It costs 1.6 to 2.2 times the time of `around`**, up to 19 millionths of a second more for an order.
- **An order can still be lost, in 4 of 197,460 cases.** All four belong to one system without a solution.

**Recommendation:** use this cleaner where projection is used and `around` was recommended. No rule, table, solver or default is changed by this step.

## 1. The comparison

A row says `c · x + k ≤ 0`. Step M42's `pointwise` lets `s` cover `r` if no coefficient of `r` and not its constant is larger than in `s`. Here `s` covers `r` if

- this is so for **some multiples** `a · s` and `b · r`, with `b > 0`, or
- `s` can't hold at all: no coefficient is negative and the constant is positive.

**Only one factor has to be tried.** Each coefficient gives a lower or an upper limit for `a / b`. A positive constant wants the largest factor, any other constant the smallest. So the decision takes one pass for the factor and one for the comparison.

**Constants over whole numbers.** Each row is first divided as in step M52, which rounds the constant. So `2x ≤ 3` and `x ≤ 1` become the same row.

**Which of two rows stays.** `x + t ≤ 0` and `x + 2t ≤ 0` say the same and aren't proportional. The one with the smaller coefficients stays, since a 2 can stop the elimination. Without such a choice the order of the rows decides whether a chain ends (`order_matters`).

| Theorem | Says |
| --- | --- |
| `covers_ok` | numbers that satisfy `s` satisfy `r`. So leaving `r` out keeps all solutions |
| `covers_iff` | the decision finds a factor whenever there is one |
| `covers_scale_left`, `covers_scale_right` | **a positive factor on either row changes nothing**, also for rows without coefficients |
| `covers_of_pointwise` | step M42's comparison is a case of this one |
| `norm_same` | rows with proportional coefficients have the same coefficients after the division |
| `mem_clean` | **exactly which rows are left**: those that can fail and follow from no other row that can. This holds for every rule that is an order |
| `clean_perm` | the rows in another order, or some of them twice, leave the same rows |
| `run_same_rows` | **the same for a whole chain**: it ends in both cases or in neither, with the same numbers of rows, so a limit can't tell them apart |

The chains, their exactness and the hidden numbers that are put back are step M52's, for every cleaner. So is the theorem that no order is lost that step M35 ends.

## 2. Examples and controls

| Example | Result | In `M78Tests` |
| --- | --- | --- |
| `2 ≤ a` and `3 ≤ 2a + 3t` | the first covers the second, with the factor 2 | `needs_factor` |
| `2x ≤ 3y` and `3x ≤ 5y` | covered, with 3/2 | `fraction` |
| Rows without coefficients | only the sign of the constant counts | `zeros` |
| Opposite directions | never covered | `opposite` |
| `2x ≤ 3` and `x ≤ 1` | one row after the division; before it only one covers the other | `same_points` |
| Step M52's `spoiled` and `M:80` | both end | `spoiled_ends`, `eighty_ends` |
| `spoiled` in another order, with factors and a repetition | ends too, by the theorem | `changed_ends` |
| **A row that isn't found**: `x + y ≤ 2` follows from `3x + 2y ≤ 5` in whole numbers | both stay, since fractions don't have this | `not_all` |
| **An order that is lost** (`N:1380`) | section 4 | `lost_stops` |
| The values of a term | the numbers from 2 on | `spoiled_values` |

## 3. The measurement

`scripts/m78/PROTOCOL.md` was written before the run, and after a trial in Python on parts of the same sets. The requests and orders are step M35's, with a limit of 200 rows. `same` divides the rows and then compares only those with the same coefficients. It shows what the proportional comparison gives by itself.

**Orders that end**, in brackets those of systems with a solution:

| | All | `pointwise` (M42) | `same` | `around` (M52) | **new** |
| --- | --- | --- | --- | --- | --- |
| The 45 difficult requests | 270 | 21 (21) | 25 (25) | 41 (41) | **49 (49)** |
| The 13 with bounds | 70 | 0 | 4 (4) | 4 (4) | **5 (4)** |
| Fresh, coefficients up to 2 | 20,854 | 237 (175) | 456 (288) | 955 (457) | **3,069 (581)** |
| Coefficients up to 1 | 21,544 | 11,061 (5,124) | 9,203 (4,792) | 12,869 (5,800) | **16,516 (5,986)** |
| Sparse | 103,728 | 71,807 (26,844) | 61,849 (26,024) | 79,981 (29,280) | **92,479 (29,863)** |
| Differences | 50,994 | 50,994 | 50,994 | 50,994 | 50,994 |

- **The proportional comparison alone isn't enough.** `same` ends fewer orders than `around` in every large set but the last. The gain needs both: different coefficients, and factors.
- **Requests with some order that ends:** 15 against 11 of the 45, and 798 against 383 of the 2,000 fresh ones, 224 against 182 of them with a solution.

**Rows**, in the orders that `around` and the new cleaner both end:

| | Made after all links, `around` | New | Most at once, `around` | New |
| --- | --- | --- | --- | --- |
| Fresh | 4,558 | 3,696 | 13 | 13 |
| Coefficients up to 1 | 107,352 | 81,770 | 19 | 19 |
| Sparse | 1,184,462 | 804,839 | 32 | 31 |
| Differences | 897,230 | 797,656 | 17 | 17 |

For the 45 difficult requests the numbers of rows are the same.

**Requests that say the same.** Each request was run again with its rows in another order, with factors from 1 to 3 and with one row twice. The new cleaner and `same` give the same answer in all 197,460 orders, and for the new one the last rows and all numbers of rows agree too. `around` changes its answer in 301 orders. `pointwise` divides nothing, so a factor alone stops nearly all its orders.

**Lower limits.** With at most 4 rows, 60,930 orders of the sparse set end, against 39,077 with `around`. With at most 12 it is 91,935 against 79,713.

**Cost.** All orders of a set, compiled, median of five runs, in milliseconds:

| | `pointwise` | `same` | `around` | **new** |
| --- | --- | --- | --- | --- |
| The 45 and the 13 | 0.15 | 0.78 | 0.72 | 1.31 |
| Fresh | 13 | 89 | 70 | 152 |
| Coefficients up to 1 | 43 | 232 | 146 | 247 |
| Sparse | 320 | 2,044 | 1,175 | 1,933 |
| Differences | 186 | 878 | 684 | 1,361 |

- For the sparse set that is 19 millionths of a second for an order, against 11.
- An order that ends does more work than one that is refused early. In the differences every order ends with every cleaner, and there the factor is 2.0.
- Times are from one machine with four cores (a cloud container), with nothing else running.

**Checks of the runs.** Python computes each of the 789,840 replies, and as many for the changed requests, with its own code, and all agree. Two cleaners that end always allow the same values of the first unknown. This is a finite computation on generated systems. It says nothing of real queries.

## 4. The orders that are lost

`N:1380` has no solution. After one link the row `x + 2y + z + 2 ≤ 0` appears, which nothing satisfies, so it covers all others. Its coefficient 2 then stops the driver at `y`. `around` keeps the other rows and finds the contradiction later.

**Such stops are frequent.** In 2,765 of the 34,348 orders that the new cleaner refuses, the only row left is one that nothing satisfies. The answer is known at that moment, and the driver doesn't say it. I counted this after the run.

## 5. What this suggests

- **P1. Use this cleaner where step M52 recommends `around`.** No claim changes.
- **P2. Let the driver end when a row can't hold.** This would settle the 2,765 orders, and no order of `around` would be lost in these sets. It is a change of the driver, so it isn't done here.
- **P3. Don't expect much for systems with a solution** beyond the difficult ones. 30 of the 45 stay refused with every order.

## 6. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M78Tests`; `scripts/m78/run.sh DIR` (four minutes after `lake build`).

**Run locally**, all with exit code 0, on Lean 4.36.0 and main ebae4568 with this step: `lake build --wfail` (2,467 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`; `mypy --strict` on the script. **Left to CI:** `scripts/test-checks.sh a` to `d`.

**Compiler settings:** the package's own, through Lake, with `backward.match.sparseCases = false`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M78Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and every example of `M78Tests`. **Finite checks, not proofs:** section 3, where the program runs as compiled code.

**Open:** a comparison that is exact for whole numbers and not only for fractions; whether `around`'s orders are all kept once the driver ends at a row that can't hold.
