# Report: step M44 (a hidden unknown with mixed coefficients)

25 December 2026 · brief: `doc/TASK-LEAN-AFTER-625.md`, M44 · base: main c353322, Lean 4.36.0 · experiment: `Cleap/Bridge/M44Scale.lean` · tests: `M44Tests.lean` · measurement: `scripts/m44` · trace: `doc/trace/M44.md`

**Any one hidden unknown can be taken out exactly, whatever its coefficients are.** Each row is first multiplied by a positive number, so that step M36's projection applies. No refusal is left, but for a place that isn't there.

- **Both directions and the least hidden number** are proved about the original rows (`takeOutAny_iff`, `takeOutAny_witness`).
- **All 33 requests that step M36 left out are covered now**, out of the 45 without a bound. In 30 of them some column leaves only rows, with no condition on a remainder.
- **An example:** the guards `2t ≤ a ≤ 3t` give exactly the values other than 1, proved for the term.
- **The price is size.** With coefficients up to 3 the numbers grow about threefold. With coefficients up to 9 they grow about seventeenfold, and conditions on remainders are left in three quarters of the columns.

**Recommendation:** use this where a column has small coefficients, and choose the column by the number of remainder cases. No rule, table, finder or default is changed by this step.

## 1. What is proved

Let `d` be the least common multiple of the coefficients of the hidden unknown, without zeros and signs (`common`). A row with the coefficient `c ≠ 0` is multiplied by `d / |c|`, its constant with it. A row with the coefficient 0 stays as it is.

| Theorem | Says |
| --- | --- |
| `scale_iff`, `scaled_iff` | a row times a positive number says the same at every point, and so do all the scaled rows together |
| `factor_mul` | the new coefficient is 0, `d` or `-d` |
| `common_least` | every number that all the coefficients divide is a multiple of `d`, so no smaller magnitude is possible this way |
| `splits` | after scaling, step M36's `splitBy` accepts the rows. The condition is that each nonzero coefficient divides `d`, and `dvd_common` gives it |
| `takeOutAny_total` | with a place below the number of unknowns, the driver always gives a result |
| `takeOutAny_iff` | what is left holds at `y` exactly when some hidden number completes `y` to a solution of the original rows |
| `takeOutAny_witness` | the hidden number that is found does so, and it is the least one |
| `takeOutAny_absent` | in a column of zeros the magnitude is 1, and the rows stay as they are |
| `derives_iff_left` | for a term in step M29's grammar: it gives the total value `m` exactly when some numbers for the remaining unknowns, with `m` first, satisfy what is left |

## 2. What is left

It has step M36's form: rows, and conditions `parity l u` that a multiple of `d` lies between two bounds. **The conditions can't be avoided in general** (`no_rows_mixed`). `x ≤ 2t`, `3t ≤ y` can be met at (0, 1) and at (2, 3), but not half way between them, at (1, 2). Every list of rows that allows the first two also allows the third.

Where all other coefficients of one of the two bounds are multiples of `d`, a row is enough. Scaling helps here: the row of a 1 is multiplied by all of `d`, so **every bound with the coefficient 1 or -1 gives only rows**. That is why the small coefficients of the 45 requests do so well.

## 3. Examples and controls

| Example | Rows | Result | Theorem |
| --- | --- | --- | --- |
| Coprime coefficients, from the term | `2t ≤ a`, `a ≤ 3t` | every value but 1; step M36 refuses the rows for the divisors 1, 2, 3 and 6 | `halfOrThird_values`, `halfOrThird_left` |
| 1 and 2, with both signs | `a ≤ t`, `2t ≤ b`, `t ≤ 3`, `3 ≤ 2t` | rows only | `ones_and_twos` |
| Midpoint | `a ≤ 2t`, `3t ≤ b` | (0, 1) and (2, 3) are allowed, (1, 2) isn't | `coprime_points`, `coprime_meet` |
| 4 and 6 | | the magnitude is 12, not 24 | `four_and_six` |
| A constant that isn't scaled | `3 ≤ t`, `2t ≤ 5` | the original has no solution. With `3 ≤ 2t` for `6 ≤ 2t`, the number 2 would pass, wrongly | `constant_scaled` |
| Times zero | | the row would say nothing. This would happen to a row without the unknown, if it were multiplied by `d / 0` | `zero_loses` |
| Zeros | a zero beside 2 and 3, a column of zeros, no rows | the row stays as it is | `zeros` |
| The only refusal | a wrong place | refused | `refusal` |

## 4. The measurement

`scripts/m44/run.sh` takes each unknown but the first out of each system. The rows are those that Lean builds from the original term. The made sets have fixed seeds. The seeds, the shapes and what is counted were chosen before the first run, but for the count of columns that are bounded on one side only, which I added afterwards.

**The 33 unbounded requests of step M25 that step M36 can't handle.** For each the column with the fewest remainder cases, chosen after trying all:

| | Median | Most |
| --- | --- | --- |
| Magnitude | 2 | 6 |
| Largest number in the rows, before | 8 | 90 |
| Largest number after | 15 | 245 |
| Rows and conditions | 5 | 8 |
| Remainder cases | 1 | 6 |

- **30 of the 33 have a column that leaves only rows.** So the request becomes an equal question with one unknown fewer, and the known finders can go on. In each of the 33 the chosen unknown is bounded from both sides, so this isn't just leaving rows out.
- This settles none of them by itself. I didn't run a finder on what is left.

**Made systems**, columns with mixed coefficients:

| | Coefficients up to 3 | Coefficients up to 9 |
| --- | --- | --- |
| Columns | 3,661 | 3,991 |
| Only rows are left | 1,924, of which 583 are bounded on one side only | 1,035, of which 603 are |
| Magnitude: median, 95%, most | 6, 6, 6 | 56, 504, 2,520 |
| Largest number before | 6, 6, 6 | 35, 40, 40 |
| Largest number after | 18, 46, 72 | 600, 7,560, 84,240 |
| Remainder cases | 1, 216, 216 | 576, 31,255,875, 16,003,008,000 |

The number of remainder cases is `d ^ k`, where `k` counts the unknowns whose coefficient in a rounded lower bound isn't a multiple of `d`. That this many cases are enough isn't proved. Step M36 proves it for all the unknowns that are left.

**Checks of the runs.** The script computes each of the 8,183 replies again with its own code, and they agree. At 1,010,358 points the reply and the hidden number were compared with a search on the original guards.

This is a finite computation on generated systems. It says nothing of real queries.

## 5. The boundary: one column

The next column would meet conditions `parity l u`, and those aren't rows. Scaling does nothing for them. Two ways are open:

- **Where only rows are left, repeat the step.** That would join steps M35 and M44, with the check after each column that no condition appeared.
- **Otherwise fix the remainders**, at the cost of section 4's last row.

## 6. What this suggests

- **P1. A chain that goes on while only rows are left.** Each link is `takeOutAny_iff`, and step M35's induction should carry over with its `split` replaced. For the 30 requests above the first link exists.
- **P2. Divide each row by the common divisor of its coefficients, and round its constant.** This keeps the numbers small between links, and is exact for natural numbers. Step M23 has the rounding.

## 7. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M44Tests`; `scripts/m44/run.sh DIR` (under a minute after `lake build`).

**Run locally**, all with exit code 0, on Lean 4.36.0 and main c353322 with this step: `lake build --wfail` (2,252 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`; `mypy --strict` on the script. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, through Lake, with `backward.match.sparseCases = false`. No times are reported.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M44Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and every example of `M44Tests`. **Finite checks, not proofs:** section 4, where the program runs as compiled code.

**Open:** a second column where a condition is left; a proof that `k` in section 4 may leave unknowns out.
