# Report: step M62 (which search for numbers goes first)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-692.md`, M62 (PR 726) · base: main 7377f536, Lean 4.36.0 · program: `Cleap/Bridge/M62Choose.lean` · tests: `M62Tests.lean` · measurement: `scripts/m62` · trace: `doc/trace/M62.md`

**A look at the rows doesn't tell well enough which of step M40's two searches should go first. The fixed order that step M49 proposed, 200 numbers in the boxes and then `dive`, stays the better advice.**

- **The best choice saves 3.3% of the time** on 5,373 unseen requests, with three results gained and one lost. The rule that I had fixed before asked for 5%.
- **The size of the constants is a bad guide.** It makes the search 9% slower than the fixed order. Once the guards have a common factor it calls every request far, and it can then change the result that a client sees (`factor_changes`).
- **Two features don't change with a common factor** (`plan_scaled`). One of them, `reach`, also proves something: if it says "far", no solution has all its numbers up to the bound (`reach_far`).
- **There is little to gain.** Whoever knew the best of the nine ways for each request would save 20%.
- **Any choice is sound** (`choose_sound`), and one budget covers the look and both searches (`choose_cost`).

No rule, table, command or default is changed, and there is no new shared interface.

## 1. The program

The boxes try small numbers first, and `dive` splits at corners of the simplex method. A `Policy` has a feature, a bound, and two plans, for near and for far. A plan says which search goes first and how much it may do. The other search gets what is left of the budget.

| Feature | A row is near at B if | Under a common factor |
| --- | --- | --- |
| `constant` | its constant is at most B | changes |
| `ratio` | its constant is at most B times its largest coefficient | stays |
| `reach` | its constant is negative, or at most B times the sum of its negative coefficients without their sign | stays |

A request is near if all its rows are.

| Design choice | Instead of | Why |
| --- | --- | --- |
| Compare `k ≤ B · c` | divide the constant by the coefficients | nothing is rounded, and a row without a coefficient needs no case of its own |
| Only the negative coefficients in `reach` | all of them | only these can make up for a positive constant, and so "far" becomes a theorem |
| A plan is data, and the program follows it | a search for each policy | one proof of the budget and one of soundness hold for all |
| The look costs 2 of the budget | no charge | it takes about 0.3 µs, as long as 2 numbers tried |
| The proposals go through step M40's check on the term | a check on the rows | the statement is about the original term, for any policy |

## 2. What is proved

| Theorem | Says |
| --- | --- |
| `near_scaled`, `plan_scaled` | each guard times its own positive factor gives the same plan, for `ratio` and `reach` |
| `holds_times` | such a factor doesn't change the solutions |
| `reach_far` | if `reach` says "far" at B, each solution has a number above B |
| `follow_cost`, `choose_cost` | the look, a first search in vain and the second search stay within the budget together |
| `follow_origin` | a run names the search whose numbers it gives, exactly where it gives numbers |
| `choose_sound`, `choose_value`, `choose_excl` | what is found is a result of the original term, and a request without a result is never answered |

And by example, in the kernel:

- **Each order has its request** (`each_order`): within a budget of 1,000 each of two requests is answered in one order and not in the other.
- **The same largest constant, and other solutions** (`same_constant`): `a ≥ 40` and `40a ≥ 40`.
- **`ratio` only guesses "far"** (`ratio_is_a_guess`): `a + b + c ≥ 20` has a solution up to 7. **All three only guess "near"** (`near_is_a_guess`): `a ≥ 8` and `b ≥ 8a`.
- **A common factor changes the result with `constant`** (`factor_changes`): the value is 0 for a system, and 4 for the same system times 2.

## 3. What a client may rely on

**That it gets some result, and no more.** A policy decides which solution is found first. Of the 5,313 requests that both `reach-8` and the fixed order answer, 489 get other numbers.

- A client that takes any result, or asks whether a given value is one, can use every policy (`contracts`).
- A client that needs a certain result, such as the smallest, can use none of them. It needs a search that proves that property.
- With a feature that a common factor changes, even an equivalent way to write the request can change the reply.

## 4. The measurement

`PROTOCOL.md` fixed the ways, the shapes of the unseen requests and the rule before one of them was drawn. The limits 40, 8 and 8 come from 6,251 training requests. Only requests that step M30's finder leaves open count. The budget is 30,000.

Results and milliseconds from the term to the checked result, 5,373 unseen requests:

| Way | Results | Time | Against `boxes-200` | 95% | 99% | Slowest |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `boxes-0` (`dive` alone) | 5,297 | 2,164 | +32.3% | 1.38 | 6.07 | 37.0 |
| `boxes-20` | 5,301 | 1,876 | +14.6% | 1.27 | 5.90 | 37.0 |
| **`boxes-200`** | 5,314 | 1,636 | | 1.02 | 5.52 | 37.0 |
| `boxes-2000` | 5,321 | 2,141 | +30.9% | 1.39 | 5.40 | 37.6 |
| `dive-1500`, then the boxes | 5,327 | 2,371 | +44.9% | 1.44 | 7.58 | 41.0 |
| `constant-40` | 5,312 | 1,789 | +9.3% | 1.20 | 5.61 | 36.9 |
| `ratio-8` | 5,316 | 1,624 | -0.7% | 1.05 | 5.08 | 36.9 |
| `reach-8` | 5,316 | 1,582 | -3.3% | 1.01 | 5.13 | 37.0 |
| `reach-8-dive` | 5,322 | 1,771 | +8.3% | 1.07 | 6.61 | 40.4 |
| the best for each, known afterwards | 5,327 | 1,316 | -19.6% | | | |

The time against `boxes-200` for each set:

| Set | Open requests | `constant-40` | `ratio-8` | `reach-8` | `reach-8-dive` |
| --- | ---: | ---: | ---: | ---: | ---: |
| `middle`, other constants | 1,001 | -4.2% | -4.8% | -3.1% | +13.2% |
| `base` | 631 | +4.7% | +4.3% | +2.5% | +12.7% |
| `rows`, a factor for each guard | 820 | +16.1% | -5.2% | -6.0% | +2.8% |
| `whole`, all times 100 | 876 | +20.1% | -7.0% | -7.6% | +1.5% |
| `steep`, coefficients up to 20 | 1,098 | +19.0% | +16.1% | +3.3% | +13.0% |
| `sparse` solutions | 563 | -1.2% | -1.2% | -1.4% | +15.1% |
| `equation` | 384 | -34.5% | -34.8% | -34.9% | -34.1% |

- **Changed fates of `reach-8`:** it gains `Ra:1916`, `Wa:1916` (the same system twice, with factors) and `Q:434`, and loses `P:1196`.
- **Its tail:** for 1% of the requests it is more than 0.54 ms slower than the fixed order, and 4.5 ms at most. The largest gain is 15.8 ms.
- **Under factors:** of 616 requests that are open with and without factors, `constant-40` plans 295 differently and gives other numbers for 92. The other ways change nothing, down to the number of steps.
- **No way answers 46 requests.** They cost 253 ms with the fixed order and 260 ms with `reach-8`. They are open, and nothing here says that they have no result.

## 5. Why choosing gains so little

- **"Far" doesn't mean that the boxes are in vain.** The sides of the boxes double, up to 65,535, so 200 numbers can reach far. They still answer 1,304 of the 3,082 requests that `reach` calls far.
- **A mistake costs little either way.** 200 numbers in vain take about 50 µs, and a request takes `dive` alone about 120 µs (median).
- **The size of the constants says nothing about `dive`.** It needs 25 to 27 steps (median) whether they go up to 30 or to 3,000, and in 5% of the requests more than 109 to 161. None of the features sees which ones these are.
- **The training flattered the choice.** There it saved 13%, because the old sets with small constants are half of it. On the training systems with new constants it was 3% as well.

**Looked at afterwards**, so not evidence for a rule: near 2,000 numbers and far 200 instead of 20 would save 3.0% with `ratio` and 3.1% with `reach`. So the share for far requests isn't the reason.

## 6. What this suggests

- **P1. Keep the fixed order**, 200 numbers in the boxes and then `dive`, with a budget of 30,000 (P of `REPORT-M49`). Don't add a look at the rows.
- **P2. Never decide by the size of the constants**, here or in another place where a common factor may occur. If a look is wanted later, `reach` is the one to start from: it was best on the unseen requests, it ignores factors, and its "far" is a proof.

All systems are generated. On other mixtures the figures differ, as the table for the sets shows.

## 7. Checks, trusted inputs, and what is open

**Commands:** `scripts/m62/run.sh DIR` (about 7 minutes, after `lake build`). For `rows` and `whole` most of it is step M30's finder, which tries large divisors before it leaves a request open. `scripts/m62/recorded.txt` is the output behind this report.

| What | By |
| --- | --- |
| Each result | the original term in Lean, and `summary.py` without Lean, from the guards in the file |
| Each plan | worked out again by `summary.py` |
| The budget | `choose_cost`, and `summary.py` for each run |

**Timing:** one container with 4 cores and nothing else running, compiled Lean, the median of five runs for each request and way, with the order of the ways reversed in every second run.

**Run locally**, all with exit code 0, on Lean 4.36.0, on the base 7377f536: `lake build --wfail` (2,317 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m62/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M62Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the compiled runs also the compiler, and `summary.py` checks their results by other code.

**Open:** whether another cheap feature sees where `dive` is slow. The figures of the training in `PROTOCOL.md` come from a simulation, made of one run of each search. `run.sh` measures its new systems directly, and not the old sets.
