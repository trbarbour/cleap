# Report: step M77 (what an exact cut can make longer)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-754.md`, M77 (PR 811) · base: main ebae4568, Lean 4.36.0 · proofs: `Cleap/Bridge/M77Width.lean`, `M77Cut.lean` · tests: `M77Tests.lean` · trace: `doc/trace/M77.md`

**Proved: dividing a row makes none of its numbers longer**, the constant included, which exact integer bound tightening rounds up (`divide_width`). The steps of the formula aren't longer either (`made_len`).

- **So a limit on lengths needs no second check after a division.** For the check of a whole derivation it is enough to measure the rows of the request and the sums (`lines_width`).
- **The sum before a division is another matter.** Step M30's finder also divides where there are remainders, and takes them off first with multiples of `0 ≤ y`. That sum can be **one digit longer** than the fact, never more (`sum_width`): -3 with the divisor 2 becomes -4.
- **The row that comes out of such a cut is no longer than the fact** (`cut_width`), so the extra digit doesn't add up over many cuts.

No rule, table, command, default or earlier study is changed.

## 1. What is measured

The length is step M57's `len`: binary digits, without the sign. **Zero has none.** So 1 has one digit, 7 and -7 have three. `width` is the longest length in a row, with the constant.

A length says how much a number costs. It doesn't say that a row is right.

## 2. The division

Step M23 divides a row by `d` where `d` divides every coefficient, and makes the constant `-((-k) / d)`.

| Statement | Condition | Theorem |
| --- | --- | --- |
| No number of the new row is longer than the longest before | none, not even a positive or exact divisor | `divide_width` |
| The constant gets shorter | `d ≥ 2`, and the constant is neither 0 nor made of 1s only | `ceil_shorter` |
| `-k`, `(-k) / d` and `-((-k) / d)` are no longer than `k` | none | `ceilSteps_len` |
| All numbers on the way are no longer than the row, with the remainders of the test | the coefficients leave no remainder | `made_len` |
| The divisor is no longer than the row | the same, and one coefficient isn't 0 | `divisor_len` |

- **Why:** a quotient that is rounded to a whole number is never further from 0 than the number that is divided. That is a fact about whole numbers, so it holds for either sign and for a divisor larger than the constant.
- **The exact divisor is needed for the meaning.** `3a - 4 ≤ 0` divided by 2 would become `a - 2 ≤ 0`, which holds at 2 (`other_row`). Its numbers are short all the same. The check refuses it.
- **"No longer" can't be made "shorter".** 7 divided by 2 is 4 after rounding, three digits both times. So is every constant of 1s only with the divisor 2 (`ones`).

**Where a number does get long:**

- **A row of zeros takes any divisor.** The row stays short, and the divisor can have 101 digits (`zero_row`). It is part of the derivation, so a limit on a derivation from outside should cover the divisors too.
- **The test makes a remainder before it refuses.** `-1 % 1000` is 999. It is no longer than the divisor (`remainder_len`, `refused`).

## 3. The cut in step M30's finder

For a fact and each `d` from 2 to its largest coefficient the finder adds `c % d` times `0 ≤ y` for each unknown, and divides. The two rows in closed form:

| | Coefficient | Constant | Length |
| --- | --- | --- | --- |
| The fact | `c` | `k` | `w` |
| The multiples of `0 ≤ y` (`rest_sum`) | `-(c % d)` | 0 | at most `w` (`rest_len`) |
| The sum (`cut_sum`) | `c - c % d` | `k` | **at most `w + 1`** (`sum_width`) |
| After the division (`cut_divided`) | `c / d`, rounded down | `k / d`, rounded up | at most `w` (`cut_width`) |

- **Only negative coefficients can make the sum longer**, since taking off a remainder moves them away from 0. `cut_fits` says exactly when the sum stays under a limit `L` that the fact is under: `c - c % d` has to, for each negative `c`.
- **The one digit needs the finder's range of divisors.** With 1000, -1 becomes -1000 (`far`).

This corrects section 5 of step M66's report (PR 774), which says that a cut never makes a number longer than the fact has. That was given there as argued and not proved. It holds for the row that comes out, and not for the sum on the way.

## 4. When the second check can be left out

| Place | Can it be left out? |
| --- | --- |
| After a division, of the row and of the steps | **always**, if the row that is divided was measured |
| The sum of a cut, with `d` at most the largest coefficient | **yes, if one more digit is accepted there**: with facts of at most `L` digits every sum has at most `L + 1`, and every new fact at most `L` |
| The same, with a strict limit `L` | yes for a fact without negative coefficients, or of at most `L - 1` digits. Otherwise look at `c - c % d` for the negative ones |
| Any other sum: a bound read from the simplex table, the last one | **no**. A sum of `2¹⁰⁰` that is divided to 1 shows it (`long_sum`) |
| The divisor of a derivation from outside | no, because of rows of zeros |

## 5. What this suggests

- **P1. In a finder with a limit on lengths, drop the estimate for the cuts** and say that their sums may have one digit more. By step M66's measurements nearly all of its extra 14 to 20% goes there. The gain itself hasn't been measured here.
- **P2. Make the cut in one step**, as a rule that rounds the coefficients down as well. Then the longer sum isn't made. That is a change to step M23's rules, and so Tim's decision.

## 6. Checks, trusted inputs, and what is open

**Open:** the finder with the cuts unmeasured, and its time. How compiled code divides large numbers: the theorems are about the formula's values, and not about the library's working memory.

**To run it again:** `lake build Cleap.Bridge.M77Tests`.

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M77Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. All statements about lengths are proved for every row. The tests are examples.
