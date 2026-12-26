# Report: step M60 (a condition on a remainder that says nothing new)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-692.md`, M60 · base: main 7377f536, Lean 4.36.0 · experiment: `Cleap/Bridge/M60Redundant.lean` · tests: `M60Tests.lean` · measurement: `scripts/m60` · trace: `doc/trace/M60.md`

**Whether a condition on a remainder follows from the rows that are left is again a question about rows, with one unknown more.** This test is exact in both directions. So a known finder can answer it, and its answer is either checked evidence or numbers for which the condition is needed.

- **The width test alone isn't enough for the brief's own example.** For `a ≤ 2t ≤ 3a` the width is `2a`, which is 0 at `a = 0`. The exact test covers it, and so does the multiple `2 · a`.
- **On step M44's small systems 43% of the conditions go** (821 of 1,910, where the rows have a solution). In 242 of 834 columns with a condition, only rows are left now.
- **Most of the others can't go.** Of the remaining 1,089, 1,053 are needed: 707 by the finder's own reply and 346 by a search. So at most 36 were missed.
- **On the 45 difficult requests the gain is small**: 18 of 83 conditions, and one system more with a column that leaves only rows.

**Recommendation:** use the exact test after each elimination that leaves a condition, with a limit on the size of coefficients. The two other tests are hardly needed beside it. No rule, table, finder or default is changed by this step.

## 1. The question

Steps M36 and M44 take out a hidden unknown `t` with the coefficients `d` and `-d`. For a lower bound `l ≤ d t` and an upper bound `d t ≤ -u`, they leave the condition `parity l u`: some multiple of `d` lies between the two. Beside the conditions there are rows, among them `u ≤ 0` for each upper bound. A condition may be dropped if every solution of the rows satisfies it.

## 2. What is proved

| Theorem | Says |
| --- | --- |
| `width_enough` | if `-u - l ≥ d - 1`, the condition holds |
| `width_sharp` | for each smaller width there is an interval without a multiple |
| `multiple_enough` | if `d` times the value of some `m` lies in the interval, the condition holds |
| `parity_natural` | the condition and `u ≤ 0` together say that some **natural** number `t` lies between the bounds |
| `gap_iff` | where `u ≤ 0` is one of the rows: the condition fails at `y`, and the rows hold there, exactly when some natural `q` satisfies `d q ≤ l + (d - 1)` and `1 ≤ u + d q` with them |
| `redundant_iff` | so the condition follows from the rows exactly when the rows with these two have no solution |
| `check_sound` | evidence that `Reason.check` accepts is right |
| `no_reason` | numbers for which the rows hold and the condition fails rule out all evidence |
| `slim_iff` | the needs without the conditions that have accepted evidence say the same. This holds for any source of evidence; where there is none, or it is refused, the condition stays |
| `slim_exact`, `slim_witness` | about the original rows: what stays holds exactly for the others that some hidden number completes. Step M44's number is one, for **all** bounds together, and it is the least |
| `derives_iff_slim` | the same for the values of a term in step M29's grammar |

**Why the exact test works.** Among any `d` whole numbers in a row there is one multiple of `d`. If none lies in the interval, the next one is above the upper bound, but less than `d` above the lower one. That multiple is `d q`. The row `u ≤ 0` makes `q` a natural number, which the finders need.

**Evidence** has three kinds: `width`, `multiple` and `gap`. Each consists of step M23's derivations, about the rows and one or two rows more. Step M23's check works them out again.

**Only rows are premises, and no row is ever dropped.** Two conditions could otherwise justify each other, and both would go (`no_circle`).

## 3. Examples and controls

| Example | Result | Theorem |
| --- | --- | --- |
| `a ≤ 2t ≤ 3a` | the condition goes, and one row is left. The term has every number as a value, 0 too | `triple_left`, `triple_values` |
| The same with the width test | no derivation can be accepted | `triple_reasons` |
| `a ≤ 3t ≤ a + 2`, the width `d - 1` | goes | `widths_left` |
| `a ≤ 3t ≤ a + 1` | stays, and the reply names `a = 1` | `widths_left` |
| `a ≤ 2t ≤ a` | no evidence is accepted | `single` |
| `a ≤ 2t`, `b ≤ 2t`, `2t ≤ 3a`, `2t ≤ b + 1` | two of four conditions go. The two crossed ones are needed. One number satisfies all four bounds | `competing_left`, `competing_needed`, `competing_witness` |
| Two equal conditions | both stay. Without both, 1 and 1 would pass | `no_circle` |
| The row `u ≤ 0` is missing | refused. The two rows alone would wrongly drop `-3 ≤ 2t ≤ -3` | `upper_needed` |
| Rows without a solution | every condition is redundant | `vacuous` |
| Bad evidence, limits | the condition stays, with the reason | `refused`, `limited` |

## 4. The measurement

`scripts/m60/run.sh` takes the systems, columns and orders of step M44's measurement, unchanged. It asks step M30's finder about each condition, with its default limits, and only where no coefficient is above 200. I had looked at the totals before I fixed what is counted. With the limit 1,000 the first two sets gave the same replies.

**Columns whose rows have a solution.** These show what the step is worth:

| | 45 requests (32 unbounded systems among them) | Coefficients up to 3 | Coefficients up to 9 |
| --- | --- | --- | --- |
| Columns with a condition | 43 | 834 | 805 |
| Conditions | 83 | 1,910 | 2,172 |
| Dropped | 18 | 821 | 720 |
| Needed, by the finder's reply | 39 | 707 | 558 |
| No answer | 26 | 382 | 894 |
| of these needed, by a search below 10 | 21 | 346 | 661 |
| Only rows are left now | 5 | 242 | 150 |
| Fewer conditions | 11 | 251 | 262 |
| Remainder cases, median: before, after | 36, 36 | 36, 6 | 1,728, 784 |

**The unbounded systems:** 29 of 32 had a column that leaves only rows, and now it is 30.

**Columns whose rows have no solution** lose nearly all their conditions: all 2,028 with small coefficients, and 1,653 of 1,742 with large ones. That is no gain of this step, since the rows alone settle the system.

**Columns where the finder doesn't know if the rows have a solution** are few with small coefficients (67 with a condition, 58 of 150 conditions dropped). With large ones there are 1,590, and nearly all of their 6,186 conditions are above the size limit.

**The three tests**, on the conditions dropped in the first table:

| | 45 requests | Up to 3 | Up to 9 |
| --- | --- | --- | --- |
| Exact test | 18 | 821 | 706 |
| Width test | 18 | 691 | 641 |
| A multiple, by rounding the coefficients of one bound | 12 | 669 | 548 |
| Width or multiple | 18 | 757 | 669 |

The finder isn't complete, so an exact test can still miss something. The other two found 14 more there, all with large coefficients.

**Checks of the runs.** The script makes the rows again, works out each derivation line by line with its own code, and puts each point into the rows and bounds. All 14,276 replies agree.

This is a finite computation on generated systems. It says nothing of real queries.

## 5. What this suggests

- **P1. Ask the exact test in a chain of eliminations.** Such a chain can go on where only rows are left. With small coefficients nearly three in ten of the columns with a condition get there.
- **P2. Use what the finder says in its negative reply.** The point is a concrete solution of the rows without a hidden number, so it can guide the choice of the next remainder to fix.
- **P3. Divide the rows before the test.** With large coefficients the size limit is the main reason for no answer. Step M56 of this round studies the division.

## 6. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M60Tests`; `scripts/m60/run.sh DIR` (about a minute after `lake build`).

**Run locally**, all with exit code 0, on Lean 4.36.0 and main 7377f536 with this step: `lake build --wfail` (2,317 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`; `mypy --strict` on the script. **Left to CI:** `scripts/test-checks.sh a` to `d`.

**Compiler settings:** the package's own, through Lake, with `backward.match.sparseCases = false`. No times are reported.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M60Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and every example of `M60Tests`. **Finite checks, not proofs:** section 4, where the program runs as compiled code.

**Open:** a condition that follows from the rows and **another condition** that stays. The test here doesn't see it, since only rows are premises.
