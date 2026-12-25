# Report: step M36 (a hidden unknown with the coefficients 2 and -2)

25 December 2026 · brief: `doc/TASK-LEAN-AFTER-588.md`, M36 · base: main 9d7dc1e, Lean 4.36.0 · experiment: `Cleap/Bridge/M36Even.lean` · tests: `M36Tests.lean` · measurement: `scripts/m36` · trace: `doc/trace/M36.md`

**A hidden unknown with the coefficients 0, 2 and -2 can be taken out exactly, but the result isn't always a list of rows.** Between a lower and an upper bound there must be an even number, and rows can't say that.

- **The projection is exact in both directions** (`project_iff`), with a condition on the remainder where it is needed. The witness is the least number that works.
- **Rows alone are proved to be too weak** (`no_rows`): no list of rows, however long, says "some `t` has `x ≤ 2t ≤ y`".
- **An example:** the values of a term with the guard `a = 2t` are proved to be exactly the even numbers. Step M29 refuses it.
- **The condition is often not needed.** In half of the generated cases with a 2, rounding a constant is enough.
- **Of the 45 difficult requests, four more** have an unknown that can be taken out, beside the eight of step M29. The other 33 mix different coefficients.

All of it is proved for any divisor `d > 0` that is the same in all rows. No rule, table, finder or default is changed by this step.

## 1. What is proved

Write `t` for the hidden unknown. A row with the coefficient `-d` says `l ≤ d·t`, and one with `d` says `u + d·t ≤ 0`. `ceil d k` is the least whole number `t` with `k ≤ d·t`.

The others need (`needs`):

| From | Need |
| --- | --- |
| a row without `t` | the row |
| an upper bound `u` | the row `u ≤ 0`, because `t` can't be less than zero |
| a lower bound `l` and an upper bound `u`, where all coefficients of `l` or of `u` are multiples of `d` | the row `l + u ≤ 0` with the constant of that one rounded up to a multiple of `d` |
| any other `l` and `u` | `parity l u`: `d · ceil d l + u ≤ 0` |

| Theorem | Says |
| --- | --- |
| `project_iff`, `takeOut_iff` | the needs hold at `y` exactly when some `t` completes `y` to a solution of the rows |
| `At.witness_least` | the largest rounded lower bound, zero among them, is the least such `t` |
| `parity_iff` | `parity l u` says that a multiple of `d` lies between the two bounds |
| `ceil_swap` | rounding the lower bound up and rounding the upper bound down give the same condition, so one of them is enough |
| `join_iff` | the shorter forms of the table say the same as `parity` |
| `no_rows` | rows can't say `x ≤ 2t ≤ y` |
| `empty_iff`, `classes_length` | section 3 |
| `derives_iff_needs` | section 2 |

**Why rows fail.** `x ≤ 2t ≤ y` can be met at (0, 0) and at (2, 2), and not at (1, 1). A row that holds at two points holds half way between them.

## 2. Back to the term

**The grammar** is step M29's (`FirstResult`): every public value is total, and the result is the innermost unknown alone. The hidden unknown is one of the others. Then the term gives the total value `m` exactly when some numbers `ys` for the remaining unknowns meet the needs at `m :: ys` (`derives_iff_needs`).

With two unknowns nothing remains, and the needs are a test on one number. With more, a search for `ys` is left, and this step has none.

## 3. What the condition on remainders costs

**In place it costs nothing much**: at a given point it is one division for each pair.

**Later steps want rows.** The finders of steps M22 to M30 read rows, and so does a further elimination. `empty_iff` gives rows back: fix the remainder of each of the `n` other unknowns, and each need is one row about the quotients. That makes `d ^ n` cases (`classes_length`), and the needs have a solution exactly when one of the cases has one. Only unknowns whose coefficient in `l` isn't a multiple of `d` need a fixed remainder, since only `l` is rounded; the theorem fixes all of them and doesn't use this. In section 5 these are one to three.

For `a ≤ 2t ≤ b` the four cases are (`between_cases`), with `a = 2a' + r` and `b = 2b' + s`:

| r, s | Row |
| --- | --- |
| 0, 0 | `a' ≤ b'` |
| 0, 1 | `2a' ≤ 2b' + 1` |
| 1, 0 | `a' + 1 ≤ b'` |
| 1, 1 | `2a' + 1 ≤ 2b'` |

## 4. Examples and controls

| Example | Rows | Result | Theorem |
| --- | --- | --- | --- |
| Infinitely many values with gaps | `a = 2t` | exactly the even numbers | `doubled_values` |
| The brief's control | `a ≤ 2t ≤ b` | (1, 1) and (3, 3) are refused, (2, 2) and (1, 2) aren't | `between_points` |
| Step M29's row in its place | the same | it would allow (1, 1), wrongly | `between_meet` |
| Negative constants | | -3 halves to -1, rounded up | `rounded` |
| A constant with a remainder | `4b - 3 ≤ 2t ≤ a` | the row `4b - 2 ≤ a` | `rounded_row`, `rounded_upper` |
| A bound below zero | `2t = a - 3` | the odd numbers from 3 on; 1 is refused | `shifted` |
| No upper bound | `a ≤ 2t`, `5 ≤ 2t` | nothing is asked | `no_upper` |
| No lower bound | `2t ≤ a - 1` | `1 ≤ a`, with `t = 0` | `no_lower` |
| In no row, and no rows | | the rows stay as they are | `absent` |
| Conflict | `3 ≤ 2t ≤ 3` | the false row `1 ≤ 0`, though 3/2 would fit | `conflict` |
| Four rows, one witness | `a ≤ 2t`, `3 ≤ 2t`, `2t ≤ b`, `2t ≤ 7` | 2 at (0, 4), 3 at (5, 6), none at (0, 3) or (7, 9) | `shared` |
| Refusals | a coefficient 1 or 3, a wrong place, the divisor 0 | refused with the reason | `refusals` |
| Another divisor | `a = 3t` | the multiples of 3 | `thirds` |

**The first boundary** is a 1 beside a 2 in the column of `t`. It is refused, although the rows may be harmless.

## 5. The measurement

`scripts/m36/run.sh` takes each unknown but the first out of each system, with the divisors 1, 2 and 3. The rows are those that Lean builds from the original term. The two made sets have fixed seeds, chosen before the first run.

**The 45 unbounded requests of step M25:**

| An unknown can be taken out | Requests |
| --- | --- |
| with 1 (step M29) | 8 |
| with 2 | 4 |
| with 3 | 0 |
| not at all | 33 |

This only counts where the step applies. It settles none of these requests.

**How often is the condition needed?** For the divisor 2:

| Set | Unknowns taken out | With a condition on a remainder | Rows and conditions in total |
| --- | --- | --- | --- |
| 2,000 systems with coefficients up to 3 | 130 | 61 | 339 and 122 |
| 2,000 of the same, with 0, 2 and -2 at the last unknown | 2,079 | 1,020 | 7,666 and 2,369 |

- In the second set the remainder of one unknown counts in 465 cases, of two in 373 and of three in 182. So 2, 4 or 8 cases would be enough, by the remark in section 3 that isn't proved.
- In 120 of the 2,079, step M29's rows would allow a point with numbers below 6 that has no solution.
- There were at most 12 needs, and 5 in the middle.

**Checks of the runs.** The script computes each of the 24,102 replies again with its own code, and they agree. At 255,018 points the reply and the witness were compared with a search through all candidates for `t`.

This is a finite computation on generated systems. It says nothing of real queries.

## 6. What this suggests

- **P1. Mixed coefficients by scaling.** A row may be multiplied by a positive number. With coefficients 1 and 2, twice the row of the 1 has a 2. With `d` the least common multiple of the coefficients in the column, `project_iff` then applies to **any** hidden unknown, and so to the other 33 requests. The proof is one short lemma about scaled rows. The price is a larger `d`, and more cases by section 3.
- **P2. Hand the cases to a finder.** `empty_iff` turns a system with conditions into `d ^ k` systems of rows, and step M30's finder could be tried on each. An exclusion then needs one certificate for each case.

## 7. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M36Tests`; `scripts/m36/run.sh DIR` (under a minute).

**Run locally**, all with exit code 0, on Lean 4.36.0 and main 9d7dc1e with this step: `lake build --wfail` (2,206 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`; `mypy --strict` on the script. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, through Lake, with `backward.match.sparseCases = false`. No times are reported.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M36Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and every example of `M36Tests`. **Finite checks, not proofs:** section 5, where the program runs as compiled code.

**Open:** different coefficients in one column (P1); more than one hidden unknown, where a condition on a remainder would have to be eliminated in turn.
