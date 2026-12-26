# Report: step M66 (the numbers of a sum, bounded before it is made)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-726.md`, M66 (PR 754) · base: main cf83846a, Lean 4.36.0 · estimate: `Cleap/Bridge/M66Width.lean` · finder: `M66Find.lean` · tests: `M66Tests.lean` · measurement: `scripts/m66` · trace: `doc/trace/M66.md`

**The length of every number in a sum of rows can be bounded before any product is made, and the bound is tight: at most 4 bits too large in 791,933 sums.** With a limit of 64 bits the finder loses none of its answers on the 25,256 requests of step M46.

- **The bound covers products and partial sums**, not only the result (`formed_size`).
- **Where nothing was refused, the finder is step M46's**, with the same evidence and work (`find_same`). A refusal says nothing about the rows, and the reply names the first sum that wasn't made.
- **In the finder this limit comes late.** The multipliers are entries of the simplex table, and in 98% of the cases the table already had a number at least as long as any in the sum. So a limit on the simplex steps has to come first, and this one closes the gap that it leaves.
- **It costs about a fifth of the search time.**
- **For a derivation from outside it stands by itself**, since nothing limits the multipliers there. `checkWithin` is step M23's check with that limit.

No rule, table, command or default is changed.

## 1. The estimate

For `m₁ · r₁ + … + mₖ · rₖ`, one column for each unknown and one for the constants:

1. **A product** of `a` and `b` has at most `min(⌈log₂ a⌉ + len b, len a + ⌈log₂ b⌉)` bits, and none if a factor is 0. It is at most one bit more than needed (`prodSize_le`).
2. **The products of one sign** in a column: their number `c`, and the longest estimate `w`. Their sum has at most `w + ⌈log₂ c⌉` bits.
3. **A column** has the larger of its two signs. Each partial sum lies between the sum of the negative products and that of the positive ones, so this holds for every one of them, in any order.
4. **The sum** has the largest of its columns.

| Design choice | Instead of | Why |
| --- | --- | --- |
| The signs apart | one count for all | parts of different signs can't add up in length. It saves a bit for `1 - 1 + 1` (`signs`) |
| The longest product and a count | adding up powers of two | the second makes numbers as long as the ones to avoid |
| Before the division | a limit on the row that is left | the long number is made before the division |
| The estimate fails where the sum does, for the same reason | an estimate of 0 for a bad sum | "too wide" and "wrong" stay apart (`loads_error`) |
| A sum that is refused is left out, and the search goes on | an immediate stop | other facts can still lead to an answer. It happens (section 4) |

| Theorem | Says |
| --- | --- |
| `formed_size` | no product and no partial sum that step M23's `total` makes is longer than the estimate |
| `width_le` | the estimate is at most the longest product's length, plus 1, plus `⌈log₂ k⌉`. So a refusal means that a product is nearly as long as the limit |
| `sumWithin_made`, `sumWithin_wide` | a sum that is made is the original one. A wide one has a value, and the reported number of bits is a limit that lets it through |
| `checkWithin_made`, `checkWithin_sound` | an answer of the limited check is step M23's |
| `find_same`, `find_more` | the finder without a refused sum is step M46's, and then a larger limit changes nothing |
| `find_wide` | with a refused sum, a stop never claims to be complete |
| `seek_excl`, `seekValue_excl`, `seek_result` | an exclusion and a point hold for the original term, with every limit |

## 2. Small cases

| Case | Result (`M66Tests`) |
| --- | --- |
| No part, the multiplier 0, a row of zeros | 0 bits (`zeros`) |
| `2⁴⁰ · (3x + 1)` and `2⁴⁰ · (-3x - 1)`, which add up to 0 | 42 bits, and the products do have 42 (`cancels`) |
| The same with a limit | made with 42, refused with 41 (`cutoff`) |
| One multiplier of 10,000 bits | refused by its length (`huge`) |
| `2¹⁰⁰⁰ · (a - b + 1)`, divided by `2¹⁰⁰⁰` | refused at 64, though the row that is left has one bit (`numerator`) |
| A right and a wrong derivation with a multiplier of 1,001 bits | both get "too wide" at 64. At 1,001 one is accepted and the other refused with its reason (`no_verdict`) |
| `E:669` | 2 bits are enough, and with 1 the reply names the bound of the first unknown (`e669_found`) |
| `2¹⁰⁰ ≤ 0`, a contradiction by itself | needs 101 bits, since the last sum is made from this one fact too (`one_fact`) |
| `16a ≤ 16b` with `17b + 17 ≤ 17a` | needs 9 bits. With 8 the refused sum is the last one, and the reply gives no outer reason (`last_sum`) |

## 3. Estimated and real lengths

`scripts/m66/PROTOCOL.md` was fixed before the first run. The first five sets are step M46's. `long` has 500 systems with coefficients of up to 40 bits, and `stretched` 500 of step M33's systems, each guard times a number of up to 60 bits.

How many bits the estimate was too large, for each sum that the finder makes:

| Sum | 0 | 1 | 2 | 3 | 4 | more |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| the bound of an unknown | 1,838 | 2,412 | 1,748 | 399 | 14 | 0 |
| a cut | 577,189 | 193,570 | 0 | 0 | 0 | 0 |
| the last sum of a derivation | 9,516 | 4,079 | 1,069 | 99 | 0 | 0 |

The most bits in a request, for the bounds of unknowns:

| Set | Estimate: median, most | Made: median, most | Left after the division: median, most | Simplex table: median, most |
| --- | ---: | ---: | ---: | ---: |
| `m33` | 9, 27 | 8, 24 | 3, 9 | 10, 27 |
| `m45` | 4, 14 | 4, 12 | 2, 5 | 6, 17 |
| `parts` | 4, 12 | 4, 11 | 1, 4 | 6, 13 |
| `thousands` | 27, 54 | 27, 52 | 4, 10 | 39, 63 |
| `scaled` | 27, 40 | 26, 39 | 2, 6 | 37, 52 |
| `long` | 73, 118 | 72, 115 | 15, 40 | 105, 151 |
| `stretched` | 80, 156 | 79, 154 | 2, 6 | 94, 193 |

- **The sums are long and their results short.** In `stretched` a sum of 79 bits typically leaves a row with 2. So the length of the facts says little about the work behind them.
- **The table is usually longer than the sum.** I compared the two maxima for each request and kind of sum with a simplex table behind it, 16,425 pairs. In 271 the sum was longer, by 2 bits at most on the first four sets and by up to 36 on `stretched`.

## 4. Lost answers

Answers lost against step M46's finder, with the answers gained in brackets:

| Bits | `m33` | `m45` | `parts` | `thousands` | `scaled` | `long` | `stretched` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 2,659 | 697 | 835 | 595 | 258 | 313 | 428 |
| 8 | 907 (3) | 62 | 68 | 595 | 247 (1) | 312 | 421 |
| 16 | 56 (3) | 0 | 0 | 451 (2) | 165 | 307 | 401 |
| 32 | 0 | 0 | 0 | 131 | 13 | 263 | 358 |
| **64** | **0** | **0** | **0** | **0** | **0** | **109 (1)** | **205** |
| 128 | 0 | 0 | 0 | 0 | 0 | 1 | 34 |
| 10⁹ | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

- **By the rule fixed before, 64 is the default.** It is the smallest of the six that loses nothing on the first five sets.
- **Most losses are at the last sum.** The table had the contradiction, and the sum that proves it was refused. With 64 bits `long` has 101 such stops, beside 109 lost answers. That sum is made once, so it could have a larger limit of its own.
- **The losses on `stretched` come from the scaling, not from the systems.** Dividing each guard by its common factor first (steps M52 and M56) would bring back the small numbers of `equalities`. I haven't measured that here, because neither step is in this base.

## 5. Cost

Microseconds of the compiled search, median of three runs for each request:

| Set | Step M46: median, 99%, all together | With 64 bits: median, 99%, all together | More |
| --- | ---: | ---: | ---: |
| `m33` | 9, 3,034, 1.37 s | 10, 3,414, 1.57 s | 14% |
| `m45` | 5, 230, 0.074 s | 6, 285, 0.089 s | 20% |
| `parts` | 3, 295, 0.149 s | 4, 358, 0.177 s | 19% |
| `thousands` | 25, 9,684, 2.42 s | 28, 11,123, 2.86 s | 18% |
| `scaled` | 12, 10,032, 0.26 s | 14, 11,444, 0.32 s | 20% |
| `long` | 35, 14,657, 1.19 s | 31, 16,321, 1.40 s | 17% |
| `stretched` | 46, 13,592, 0.52 s | 37, 16,350, 0.61 s | 17% |

**Nearly all of it goes to the cuts**, 770,759 of the 791,933 sums, and there a much simpler look would do. A cut adds one fact to small multiples of `0 ≤ y`, and it never makes a number longer than the fact has. This is argued, not proved (P2).

## 6. What remains unbounded

- **The simplex table.** Nothing here limits it. That was so in step M46 too.
- **The common divisor of the multipliers** (`lowest`) is taken before the estimate, on numbers of the table.
- **Finding a length in the kernel** takes a step for each bit, so `huge` has 10,000 bits and not a million. Compiled code reads it off.
- **The number of sums** has its own limits: rounds, facts and divisors.
- **`sum_width` and `add_width` are about one sum.** That every sum of a run passes the gate follows from the code, where `Kept.add` and `before` are the only places that make one. The evidence is then checked again by step M23's check, which has no limit but makes the same sums.

## 7. What this suggests

- **P1. Use the limit together with one on the simplex steps**, not alone. The step with the finder that has all limits (M63) is the place.
- **P2. Skip the estimate for cuts**, once it is proved that a cut makes no number longer than its fact. That would remove nearly all the cost.
- **P3. `checkWithin` where a derivation comes from outside**, if step M48's way of supplying one is adopted. That is Tim's decision.
- **P4. Give the last sum a larger limit of its own.** It is made once, and it had most of the losses.

All systems are generated. Nothing here says how long the numbers in users' queries are.

## 8. Checks, trusted inputs, and what is open

**Commands:** `scripts/m66/run.sh DIR` (two minutes after `lake build`).

| What | By |
| --- | --- |
| Each derivation and each point | the type of the reply, and `summary.py` again without Lean, from the rows in the file |
| The open finder gives step M46's reply and work on every request | `find_same`, and `summary.py` |
| A stop that doesn't say "wide" is step M46's own | `find_same`, and `summary.py` |
| No two ways contradict each other | `summary.py` |
| The real lengths, never above the estimate | `formed_size`, and a copy of the loops in `Measure.lean`, which stops if its reply differs from step M46's |

**Timing:** one container with 4 cores and nothing else running, compiled Lean. The second of the three runs has the reverse order of ways.

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m66/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M66Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the compiled runs also the compiler, and `summary.py` checks their evidence by other code.
