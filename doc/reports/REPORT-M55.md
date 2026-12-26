# Report: step M55 (one exclusion for all remainders)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-654.md`, M55 · base: main 790d90cb, Lean 4.36.0 · experiment: `Cleap/Bridge/M55Shared.lean` · tests: `M55Tests.lean` · measurement: `scripts/m55` · trace: `doc/trace/M55.md`

**One certificate can exclude all `d ^ n` cases of the remainders at once, and on the measured systems it nearly always exists.** Checking it makes no case.

- **1,503 of step M45's 1,514 exclusions** get one derivation in place of one for each case. So do 45 of the 46 systems where step M45 had no answer within 256 cases.
- **The evidence is small.** In the set with 5 to 7 unknowns its median is 34 characters, against 3,444. For 256 cases Lean needs 2.0 seconds for the cases, and about 0.02 for the one derivation.
- **The reason is simple:** a sum that serves all cases is one that doesn't need their remainders (`boxLow_eq`). So it can be stated and checked about the needs themselves.
- **The cases weren't needed for any of these exclusions.** Step M30's finder also excludes all 1,559 systems from the original rows, before an unknown is taken out. I added this comparison after seeing the first results.

**Recommendation:** for an exclusion, don't start with the cases. Try the finder on the original rows, or one derivation after an elimination. Keep the cases for points and for the few systems that are left. No rule, table, finder or default is changed by this step.

## 1. The certificate

In the case with the remainders `c`, step M45 has one row for each need. Only its constant depends on `c`, and it is rounded up. Take a natural multiplier for each row and add up.

| Step | Theorem |
| --- | --- |
| The coefficients of the sum are the same in each case | `constant_bound` |
| `d` times its constant is at least an affine term in `c` | `constant_bound`, from `up_le` |
| The least value of that term over all remainders, exactly | `boxLow_le`, `boxLow_reached` |
| **No negative coefficient and a least value above 0: every case is excluded**, and so are the needs | `combo_case`, `combo_cases`, `combo_sound` |

**Both conditions are needed.** For `2 ≤ a` the constant is above 0 for both remainders, and still 2 is a solution (`coefficients_count`).

**With no negative coefficient the least value is at the remainders 0** (`boxLow_eq`). It is then the constant of the sum. So the bound over the remainders reduces to a statement about rows without them.

**The rounding that is left.** A constant may be rounded up to a multiple of the common divisor of `d` and the row's coefficients, whatever the remainders are (`up_le`). In `2a + 1 ≤ 4t ≤ 2a + 1` that makes the difference (`odd_rounded`).

**One derivation with divisions.** `loose` gives for each need the row with these constants, and `loose_holds` proves that the need implies it. Any derivation of step M23 about the loose rows then excludes all points (`shared_sound`), all cases (`shared_cases`), the original rows (`rows_shared`) and the original term (`term_shared`). This contains the fixed multipliers as the case of one line. I didn't prove that containment.

## 2. Where reuse ends

`Below` relates a line about the loose rows to the same line in one case. `d` times the constant of the case is at least the value of the loose line at `c`.

| Step of the derivation | The relation |
| --- | --- |
| a row to start from | holds (`below_row`) |
| a sum | holds, and nothing is lost (`below_plus`) |
| **a division** | holds, **but the case rounds for its own remainders and the loose row once for all** (`below_div`). In `division_loses` the bound is reached before the division and isn't after it |
| the end | a loose constant above 0 gives one above 0 in each case (`below_end`) |

So a division doesn't forbid reuse. It fails where the end needs what only the rounding in a case gives. The first rounding, from the needs to the rows of a case, can lose in the same way.

**`no_shared` is the test for it: where the loose rows have a solution, no derivation serves all cases.** The smallest example that I have is `a + 3 ≤ 2t ≤ 3 - a` (`same_steps`). Both cases have the same row `2z + 1 ≤ 0`, so even their constants are equal. But the loose row is `2a ≤ 0`, and 0 satisfies it.

**Equal steps in every case are therefore no licence.** The bound has to be checked.

## 3. The search, and controls

`settle` gives the loose rows to step M30's finder. A derivation is the answer. A point of the loose rows is tried on the needs, and is an answer if they hold there. Otherwise step M45's search goes through the cases, within its limits, or says that there is no answer. Neither answer rests on the search.

| Control | Result | In `M55Tests` |
| --- | --- | --- |
| One line for four cases, and the term has no value | accepted | `between_combo`, `between_excl` |
| `3 ^ 60` cases | one line, no case made | `many_shared`, `many_none` |
| **A least constant of zero** | refused; there is a solution | `zero_minimum` |
| **One corner with a solution**, three of four cases excluded | refused; the search finds the point | `one_corner` |
| **Bounds that hang together**: `a ≤ 2t ≤ a - 1` | accepted. The least of each bound by itself would add up to 0 | `correlated` |
| **A case that comes twice** | step M45's check refuses it, though the number is right. The one derivation names no case | `duplicated` |
| Even and odd with different reasons | four cases, and no answer with a limit of three | `clash_cases` |
| A negative coefficient, the divisor 0, no multipliers | refused | `coefficients_count`, `nothing` |

## 4. The measurement

`scripts/m55/run.sh` uses the 2,749 searches of step M45, with the same limits and at most 256 cases. Both ways start afresh. What is counted was fixed before the first full run, except the finder on the original rows. The machine is a cloud container with 4 cores, and nothing else ran. Each time is the least of five runs of compiled code.

**The fraction covered:**

| | Exclusions of step M45 | One derivation for all |
| --- | ---: | ---: |
| The same steps in every case | 1,006 | 1,003 |
| Other steps in some cases | 508 | 500 |
| **All** | **1,514** | **1,503** |
| No answer within 256 cases (up to 4,096 needed) | 46 | 45 |

Nine of the 1,503 use a division.

**The bounds, for the 1,006.** Each has one sum for all cases, and its least constant is above 0.

| Bound for the constant | Above 0 |
| --- | ---: |
| going through the cases | 1,006 |
| **the affine bound** | **1,002** |
| the same without the shared rounding | 998 |
| the least of each row by itself, added up | 947 |

In the four that are missed the bound is exactly 0. One of them has another derivation for all cases.

**Size and time, where both ways exclude (1,503):**

| | Cases: median, 95%, most | One: median, 95%, most |
| --- | --- | --- |
| Characters of evidence | 103, 3,401, 13,560 | 19, 34, 98 |
| Time to find, µs | 15, 949, 9,026 | 3.6, 19, 79 |
| Time to check, µs | 3.3, 164, 1,062 | 1.7, 8.1, 21 |

- Over all 2,749 searches, finding and checking took 627 ms with step M45 and 102 ms with `settle`. That includes the failed first attempts.
- **In the kernel**, `lake lean` on a file with the evidence, median of three, less the time of the file without it: for 81 cases 0.55 s against less than 0.02 s, for 256 cases 1.98 s against about 0.02 s. `scripts/m55/kernel.py` writes these files, for the systems `R:3` and `R:2`.

**What the cases are still for:**

| Searches | Answered by |
| --- | --- |
| 1,189 with a point | 1,041 by the loose rows, 148 by the cases. The finder on the original rows has 1,023 |
| 1,559 excluded | 1,548 by one derivation, 11 by the cases. **The finder on the original rows has all 1,559** |
| 1 open | none of the three |

**Checks of the runs.** The script makes the loose rows again with its own code, works out every derivation line by line, puts every point into the original guards, and checks step M45's evidence as before. For systems with at most four unknowns it searched the numbers below 6 and found no solution of an excluded one. All 2,749 replies hold.

This is a finite computation on generated systems. It says nothing of real queries.

## 5. What this suggests

- **P1. Leave the cases out for exclusions.** Step M30's finder on the original rows did as well or better on every one of these systems. An elimination is still wanted where the values themselves are asked for.
- **P2. Split only the remainders that matter.** For the 11 systems that need cases, one could fix the remainder of one unknown and try one derivation for each value, and only then fix another. I haven't tried it.

## 6. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M55Tests`; `scripts/m55/run.sh DIR` (under a minute after `lake build`); `scripts/m55/kernel.py DIR wide R:2 4 4`, then `lake lean` on the three files.

**Run locally**, all with exit code 0, on Lean 4.36.0 with this step on main after PR 695: `lake build --wfail` (2,317 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b`, `c` and `d`.

**Compiler settings:** the package's own, through Lake, with `backward.match.sparseCases = false`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M55Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and every example of `M55Tests`. **Finite checks, not proofs:** section 4, where the program runs as compiled code.

**Open:** whether the loose rows without a natural solution always have a derivation; the one system without an answer.
