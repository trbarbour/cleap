# Report: step M96 (checks before a pivot, for products and for quotients)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-867.md`, M96 (PR 928) · base: main a5558f9c, Lean 4.36.0 · proof: `Cleap/Bridge/M96Gate.lean` · tests: `M96Tests.lean` · trace: `doc/trace/M96.md`

**Yes, some safe steps that step M57 refuses become possible at the same limit, but only those that it misses by one digit or two.** A new check refuses a pivot exactly if one of its numbers is over the limit, and makes no longer number itself. More than two digits can't be gained: step M57's bound is never further off.

**The products are the obstacle, not the quotients.** Between two tables of `d` digits there can be products of `2 · d` digits. There are never longer ones, so a limit for the tables is enough to limit everything.

## 1. What is proved

| Theorem | Says |
| --- | --- |
| `precise_iff`, `gate_iff` | The check allows an operation exactly if every number that it makes is within the limit. This holds for every table, also for rows of different lengths. |
| `making_fits`, `share_fits`, `look_fits` | The check itself makes no number above the limit, also when it refuses. This covers the threshold `2 ^ T - 1`, its shares and what each entry needs. |
| `pivot_agrees` | What the gate lets through is step M30's pivot. |
| `gate_close` | If the gate allows a pivot, step M57's bound is at most two digits over the limit. The rows must have one length. |
| `quotient_fits`, `after_size` | The new table is within `after`: the length of the old one, or step M57's bound plus 1, less the length of the denominator. This uses step M87's exact divisions. |
| `all_twice` | If a table and the next one are within `d` digits, all numbers on the way are within `2 · d`. |

**How the check avoids the products.** `|x · a| ≤ T` holds exactly if `|x| ≤ T / |a|`. One division serves a whole row. Once both products are known to fit, they are made. If they have different signs, `|X| ≤ T - |Y|` says whether their difference fits too. The gate asks step M57's bound first, so the exact check runs only where that bound refuses.

**Why a difference is within `2 · d`.** It is a number of the next table times the denominator. That is so even if the products nearly cancel.

## 2. The cases of the brief

"Bound" is step M57's, "needed" the longest number that the pivot makes, "new table" the bound `after` and the real length. All in digits, all from `M96Tests`.

| Asked for | Test | Bound | Needed | New table: bound, real |
| --- | --- | --- | --- | --- |
| almost cancelling products (256 - 255) | `cancel` | 11 | 9 | 11, 5 |
| opposite signs (225 + 225) | `opposite` | 9 | 9 | 9, 9 |
| the same numbers with one sign | `same_sign` | 9 | 8 | 9, 4 |
| zero | `zero_entry` | 6 | 5 | 6, 5 |
| a small quotient with a large numerator (10^6 / 1000) | `small_quotient` | 21 | 20 | 12, 10 |
| malformed rows | `ragged` | 35 | 1 | |

A pivot on 0 is refused at any limit (`zero_pivot`). In `ragged` step M57 counts an entry that has no partner, and that `Tab.pivot` leaves out. Such a table can't come from well-formed guards. `remainder` shows that the bound for quotients is wrong if a division isn't exact: `-1 / 4` is rounded to -1.

## 3. What it means for requests

This part is a count on 4,000 random systems with a fixed seed, not a proof (`scripts/m96/Count.lean`). "Finder" is the whole finder of step M30, with coefficients up to 9 and long constants. "Method" is the simplex method alone, with long coefficients too. The four right columns say how many answers are left with a check at the given limit.

| Requests, digits of their numbers | Answers without a limit | Limit | Step M57's bound | The exact check | `after` only | Tables only |
| --- | --- | --- | --- | --- | --- | --- |
| finder, 16 | 424 | 32 | 383 | 402 | 424 | 424 |
| finder, 64 | 417 | 64 | 98 | 99 | 98 | 100 |
| finder, 128 | 437 | 256 | 437 | 437 | 437 | 437 |
| method, 16 | 500 | 32 | 96 | 171 | 96 | 188 |
| method, 16 | 500 | 64 | 278 | 308 | 432 | 480 |
| method, 32 | 500 | 64 | 74 | 165 | 75 | 172 |
| method, 32 | 500 | 128 | 260 | 293 | 422 | 464 |
| method, 64 | 500 | 256 | 247 | 287 | 418 | 462 |

- **The exact check helps most where the limit is exactly twice the length of the guards' numbers.** Then the first products just fit, and the bound is one digit over. A limit that is one or two digits larger has the same effect without a new check.
- **A limit for tables only keeps many more answers** with long coefficients, but its products are up to twice as long. A common limit of twice the size allows products of that length too, and then even step M57's bound keeps more answers: 491 at 128 digits against 480 for tables at 64, in the line "method, 16". The full counts are in `scripts/m96/recorded.txt`.
- For the whole finder, with small coefficients, the differences are small.

In every run the two bounds were as the theorems say. The script stops if they aren't.

## 4. What this does and doesn't say

- **Nothing was timed.** The gate's first question is step M57's bound, so it isn't cheaper than that. The exact check runs once more over the row only when the bound refuses.
- **No finder uses the gate.** The agreement is proved for one pivot, and the counts come from runs without a limit.
- **The comparison of ratios** has an exact check as well. Its products are within twice the table's length (`M57Bits.times`).
- **No result of step M95 is used.**

## 5. Proposal

Don't add the exact check to a finder: two digits more in the limit do the same. If the check before each pivot is found too slow, it can go: check each new table only. `all_twice` says that nothing longer than `2 · d` was made on the way, up to the first table that is over the limit. For the pivot to that table, step M57's `need_size` gives `2 · d + 1`.

## 6. Commands and checks

`lake build Cleap.Bridge.M96Tests` runs all proofs and tests of this step. `lake env lean --run scripts/m96/Count.lean` repeats the counts in a few seconds. Axioms: at most `propext` and `Quot.sound`.

My first set of requests, with long coefficients for the whole finder, didn't end within eight minutes, because step M30's finder tries each divisor up to the largest coefficient. It gave no numbers. In the second set the random constants of 128 digits were never above 0. I repaired that before writing this report, and the table has the third run.

**Run locally**, all with exit code 0, on Lean 4.36.0, on the base a5558f9c: `lake build --wfail` (2,683 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

The review of PR 963 found that the threshold was first made as `2 ^ T`, with one digit too many. It is now made within the limit. After that change I ran the build of `M96Gate` and `M96Tests`, the counts with the same result, and the two text checks `check-forbidden.sh` and `check-guard-order.sh`, on main 72e626e4. The rest is left to CI.
