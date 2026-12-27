# Report: step M110 (how large is the first number over a limit?)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-928.md`, M110 (PR 976) · base: main aa683e36, Lean 4.36.0 · proofs: `Cleap/Bridge/M110Over.lean` · tests: `M110Tests.lean` · counts: `scripts/m110` · trace: `doc/trace/M110.md`

**Yes, a good table with `d` binary digits can need `2d + 1` digits in its next step, for every `d` from 2 on. The finder's own method gets there, from the first step on. So step M57's bound can't be made smaller for good or for reachable tables. What can be made smaller is the bound for the numbers that stay: by the digits of the denominator less one.**

- **The contract if nobody looks before the step:** its numbers have at most `2d + 1` digits, there are at most four for each place, and the new table has at most `2d + 1 - ⌊log₂ D⌋` for the denominator `D`. With a denominator above 1 that is `2d` or less.
- **Looking after the step in place of before it costs one step of that size.** It avoids needless stops. In 1,500 generated requests with 6 to 8 unknowns, step M57's bound stops 1,054 with a limit of 64 digits, and in 949 of them no longer number would have stayed.

No rule, table, command or default is changed. No finder with this check is built here.

## 1. The three kinds of tables

`M` is the largest number of a table, and `D` its denominator. In one place a step makes two products, their difference, and the quotient by `D`.

| | A product | The difference | The number that stays |
| --- | --- | --- | --- |
| Any table | `M²` | `2M²` | `2M² / D`, rounded away from 0 |
| Good (step M87: the divisions are exact) | `M²` | `2M²` | `2M² / D` |
| Reached by the finder from guards within `M` | `M²` | `2M²` | `2M² / D` |

**Each bound is reached**, for good tables and by the finder wherever `D` is above 1 and divides `2M`, and for `D = 1` in the first step.

**The guards that do it**, with `D · e = 2M`:

| Guard | After one step (denominator `D`) | After two (denominator `M`) |
| --- | --- | --- |
| `D a + b ≥ 1` | -1, 1, constant 1 | 0, 1, constant 0 |
| `M a ≤ 0` | `M`, `-M`, constant `-M` | `-M`, `-D`, constant `M` |
| `M a + e b ≤ e` | `M`, `M`, constant `M` | **`M e = 2M² / D`**, `M`, constant 0 |

The second step works out `M · (-M) - M · M`. The guards have the solution (0, 1), and the finder finds it.

**Where the kinds differ.** With the denominator 3 and three digits, a table that isn't good can leave -33, with six digits. In a good one the difference is a multiple of 3, so 28 is the most, with five (`not_good`, `at_most_84`).

## 2. What is proved

| Statement | Theorem |
| --- | --- |
| One place: products, difference, quotient, for any whole numbers | `product_le`, `numerator_le`, `quotient_le`, `quotient_exact` |
| **The contract**, for any table with a positive denominator | `cost`, `cost_two` |
| The comparison of two quotients needs `2d` digits | `ratio_cost` |
| **The finder takes the two steps above**, for all numbers above 0 with `D · e = 2M` | `first_step`, `second_step`, `settle_two` |
| **For each `d` from 2 on and each `D` up to `M = 2^d - 1` that divides `2M`**: the table before the second step is good and has `d` digits, the step makes a number of `2d + 1`, and `2M² / D` stays | `sharp`, `needs_all` |
| With `D = 1` the first step from two guards needs `2d + 1` digits | `first_needs` |
| With `d = 1` two digits are enough | `one_digit` |

**Choices in the design:** the bounds are about whole numbers first and digits last, because `2M² / D` is exact and digits aren't. The witness has `D` and `M` as parameters, so one proof covers all lengths, and the kernel isn't asked to run a finder on long numbers.

## 3. Small cases

All with 7 as the largest number, so three digits. "Made" is the longest number of the step, "stays" the longest of the new table.

| Case | Made | Stays | Step M57's bound | Test |
| --- | ---: | ---: | ---: | --- |
| First step, `7b + 7 ≤ 7a` and `7a + 7b ≤ 7` | 7 | 7 | 7 | `first_step_seven` |
| Second step, denominator 2 | 7 | 6 | 7 | `second_step_seven` |
| Second step, denominator 7 | 7 | 4 | 7 | `second_step_seven` |
| **A copied row** | 6 | 3 | 7 | `cancelled` |
| **A row with all signs reversed** | 6 | 3 | 7 | `cancelled` |
| **One sign reversed**: the products add up in that place | 7 | 7 | 7 | `doubled` |
| Denominator 3, not good | 7 | 6 | 7 | `not_good` |
| Largest number 1 | 2 | 2 | 3 | `one` |

`sixty_four` is the theorem for 64 digits: a good table, and a step with a number of 129.

## 4. Runs that aren't made for this

`scripts/m110/PROTOCOL.md` was fixed before the first run. 1,500 generated requests for each kind, the first round up to the bounds of all unknowns, without divisors. "Over the limit" means that a longer number stays in the table.

| Coefficients, unknowns | Limit | Runs over it | Stopped by step M57's bound | Of these, needlessly | First step over the limit makes: median, most |
| --- | ---: | ---: | ---: | ---: | --- |
| 8 digits, 3 to 5 | 16 | 1,381 | 1,390 | 9 | 19, 32 |
| | 32 | 651 | 1,110 | 459 | 49, 64 |
| | 64 | 0 | 233 | 233 | |
| 32 digits, 3 to 5 | 64 | 1,382 | 1,389 | 7 | 67, 128 |
| | 128 | 702 | 1,111 | 409 | 193, 256 |
| | 256 | 0 | 261 | 261 | |
| 8 digits, 6 to 8 | 16 | 1,483 | 1,483 | 0 | 19, 31 |
| | 32 | 1,322 | 1,437 | 115 | 49, 64 |
| | 64 | 105 | 1,054 | **949** | 116, 121 |

- **In these runs the first step over a limit never made more than twice the limit.** Of 26,386 steps one reached `2d + 1`.
- **Needless stops are common where the limit has room**, because the bound is about products, and the division makes most of them short again. Of the 1,548 stops at the largest limit of each kind, 108 come only from a comparison of ratios, which step M57 checks as well.
- **Corrected after review.** The first count left out the comparisons, and it went on after a corner that is a solution, where the finder ends (17 requests). The conclusions are the same, and `PROTOCOL.md` says what changed.

## 5. What this suggests

- **P1. Look at the table after each step, not before it**, wherever a limit is only there to keep numbers from growing. The price is at most one step with numbers of twice the length and one digit. A stop then says that a longer number was really there.
- **P2. Where no longer number may be made at all**, the look before the step stays, and its bound of `2d + 1` can't be improved for these kinds of tables. An exact check before the step is step M96's subject, and isn't used here.

This is a proposal for the next design round. It rests on counts of runs, not of lost answers.

## 6. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M110Tests`; `scripts/m110/run.sh DIR` (10 seconds after `lake build`). `scripts/m110/recorded.txt` is its output.

**Checks of the runs:** `summary.py` compares each step with `cost`, and each comparison with `ratio_cost`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M110Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel for the proofs and small cases. For section 4 also the compiler.

**Run locally**, all with exit code 0, on the base aa683e36: `lake build --wfail` (2,735 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh`.

**Open:** where `D` doesn't divide `2M`, the exact largest number for a good table isn't proved. For one place alone and up to six digits I tried all numbers by a program: `2d + 1` digits are possible with every denominator from 1 to `M`, for `d` from 2 on. The requests are generated, so they say little about real queries.
