# Report: step M57 (a limit on the numbers in one simplex step)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-692.md`, M57 (PR 726) · base: main 7377f536, Lean 4.36.0 · bound and finder: `Cleap/Bridge/M57Bits.lean` · tests: `M57Tests.lean` · measurement: `scripts/m57` · trace: `doc/trace/M57.md`

**Before each simplex step the finder can now say how long the step's numbers can get, and refuse the step.** The bound is worked out from the lengths of the numbers in the table, without a product.

- **It is safe and close.** No number is longer, products before the division included (`need_fits`). For a pivot the bound is at most two binary digits too high (`need_tight`).
- **Within the limit nothing changes:** the reply, the evidence and the work are step M30's (`find_same`). A halt is no reply, and says nothing about the request.
- **128 digits lost no answer** on 15,807 generated requests with 2 to 8 unknowns. 64 lost none on the 14,507 with small coefficients. On the 1,300 with larger ones it lost 99 answers.
- **Large numbers are stopped at once.** With 16 unknowns and coefficients of 512 digits the simplex method alone takes 81 ms (median, 280 ms at most). With the limit it stops after 0.03 ms.
- **It doesn't replace a limit on divisors.** A coefficient of 100 digits can pass the limit, and step M30 would try each smaller number as a divisor. The two belong together (P1).

No rule, table, command or default is changed.

## 1. The bound

A pivot replaces each number `x` of the table by `(x·a - b·y) / d`. Here `a` is the pivot, `b` stands in its column, `y` in its equation, and `d` is the common denominator. The division is exact, so the result can be short while the products were long. The bound is about the products.

For one equation let X, A, B and Y be the numbers of binary digits of its longest number, of `a`, of `b`, and of the longest number in the pivot's equation. Then nothing is longer than `max(X + A, B + Y) + 1`. A product with 0 counts nothing, and the 1 falls away if there is only one product. The bound of the step is the largest over the equations.

Before a pivot in `Tab.bound` the finder compares ratios by multiplying across. These products can be longer than those of the pivot (`ratios`: 62 against 43), so the comparison has a bound and a check of its own.

| Design choice | Instead of | Why |
| --- | --- | --- |
| Lengths of the actual equations | one length for the whole table, `2S + 1` | the same work, and it isn't loose. `2S + 1` is proved too (`need_size`) |
| The check comes before the operation | a look at the new table | after a cancellation the new table is short: products of 81 digits can leave only zeros (`cancels`) |
| All pairs of candidates for the ratios | the pairs that are really compared | known before the first product. In the measurement it was at most one digit too high |
| A halt is outside the type `Reply` | one more reason to stop | nobody can take it for "no new fact" |
| Notes of a type that the client chooses | a second, instrumented copy of the loops | the measured program is the proved one. With a list as notes the same function gives the statement about whole runs |
| A pivot on 0 has its own refusal | a premise | step M30's pivot on 0 makes a table with the denominator 0 (`zero_pivot`). It is proved that the finder never asks for one (`find_pivots`) |

| Theorem | Says |
| --- | --- |
| `need_fits` | no number that the operation makes is longer than the bound |
| `need_tight` | in a table whose equations all have the same length, a pivot makes a number that is at most two digits shorter |
| `pivot_count` | a pivot makes at most `4 · equations · (columns + 1)` numbers. With `need_fits` this bounds all the digits of one step |
| `find_same`, `find_more` | a reply is step M30's, and a higher limit keeps it |
| `find_noted` | in a whole run no pivot and no comparison makes a longer number than the limit |
| `seek_excl`, `seekValue_excl`, `seek_result` | an exclusion and a point hold for the original term, with every limit |

## 2. One step, and many

These are different statements, and only the first helps in practice.

- **One step:** the new table is at most as long as the old one or the bound (`pivot_size`).
- **Many steps without a check:** all that follows is that the length may double each time (`pivots_size`: `S' + 1 ≤ 2^k · (S + 1)`). After ten steps that is useless.
- **Many steps with the check:** each one is within the limit, however many there are (`find_noted`). This needs nothing about growth.

**The real growth is much slower, and I haven't proved it.** The numbers of such a table are determinants of the first one, so Hadamard's bound for n unknowns and D digits is about `n · (D + ½ log₂ n)`. In all 320 systems of the set `long` the tables stayed below it, and no division had a remainder in any run. A proof would let one say in advance which requests can't halt: `2H + 1` digits would do for the first round, with H for that bound.

## 3. Small cases

| Case | Result (`M57Tests`) |
| --- | --- |
| Two equal equations with numbers of 41 digits | bound 83, products of 81, all differences 0. With 83 the step is made, with 82 it isn't (`cancels`, `step_cutoff`) |
| 0 in the column of the pivot | bound 5, and `7 · 3 = 21` has 5 digits (`zero_in_column`) |
| A pivot on 0 | refused, with every limit (`zero_pivot`) |
| `7a + 1 ≤ 5b`, `7b + 1 ≤ 5c`, `7c + 1 ≤ 5d`, `7d + 1 ≤ 5a` | from 3 digits to 16 in three steps, bound 18. Excluded with the limit 18, halted with 17 (`ring_grows`, `ring_cutoff`) |
| Step M30's `E:669` | the same derivation with 9 digits, a halt with 8 (`e669_same`) |
| A request with a result and one without, both with 5 digits | the same halt (`halts`) |
| Coefficients of 201 digits, limit 64 | the first step is refused (`huge_refused`) |

## 4. The bound against the numbers

`scripts/m57/PROTOCOL.md` was fixed before the first run. `m33` and `m45` are requests of earlier steps with coefficients up to 5. `thousands` has coefficients up to 5,000, and `scaled` has guards that were multiplied by up to 500. Binary digits, for the whole search of each request:

| Set | Requests | Longest in the guards | Longest number made: median, 99%, most | Largest bound: median, 99%, most |
| --- | ---: | ---: | ---: | ---: |
| `m33` | 10,162 | 7 | 7, 40, 53 | 8, 40, 53 |
| `m45` | 4,345 | 7 | 5, 20, 28 | 6, 21, 30 |
| `thousands` | 1,000 | 15 | 50, 108, 114 | 51, 109, 115 |
| `scaled` | 300 | 12 | 34, 88, 97 | 36, 89, 97 |

In 161,649 operations the bound was never too low, for a pivot never more than 2 too high, and for a comparison never more than 1.

**The simplex method alone** on n random guards with n unknowns, 20 systems of each kind (median, and the most):

| n | Digits | Steps and comparisons | Longest in a table | Hadamard | Largest bound |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 8 | 9 (23) | 30 (33) | 37 | 47 (63) |
| 4 | 512 | 11 (19) | 1,537 (2,049) | 2,053 | 3,069 (4,096) |
| 8 | 32 | 21 (70) | 195 (256) | 269 | 384 (455) |
| 12 | 128 | 43 (83) | 1,155 (1,415) | 1,559 | 2,177 (2,824) |
| 16 | 8 | 53 (256) | 100 (121) | 161 | 184 (231) |
| 16 | 512 | 51 (179) | 5,638 (7,178) | 8,225 | 10,249 (14,352) |

The table is about as long as the number of unknowns times the digits of a coefficient, and the products are twice that.

## 5. Lost answers and time

Answers lost against step M30:

| Limit | `m33` | `m45` | `thousands` | `scaled` |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 1,209 | 74 | 457 | 226 |
| 32 | 187 | none | 258 | 137 |
| 48 | 2 | none | 225 | 65 |
| 64 | none | none | 72 | 27 |
| **128** | **none** | **none** | **none** | **none** |

**By the rule fixed before, 128 is the recommended limit.** None of the four sets ever halts there. For coefficients up to 5 a limit of 64 is enough.

**The price of the check.** All requests together, with the limit 128, where nothing halts: `m33` 1.55 s against 1.34 s, and `m45` 0.090 s against 0.073 s. That is 16% and 23%. The median request takes 10 µs against 9. On `thousands` and `scaled` the divisors take nearly all of the time, and the difference is smaller than the noise.

**More unknowns need more digits.** For the simplex method alone, with coefficients of 8 digits, the limit 128 halts none of 20 systems with 4 unknowns, 1 with 8, 14 with 12 and 19 with 16. Whether these would have had an answer wasn't tried. The finders' requests had 8 unknowns at most, and small coefficients where they had more than 5. So a client with more should set the limit by the table in section 4.

`summary.py` also confirms on each request that a limit gives the old reply exactly if it reaches the largest bound of that request, and a halt otherwise.

## 6. What remains unbounded

- **The divisors.** Step M30 tries each number up to the largest coefficient of a fact. On `thousands` this takes nearly all of the time, with the limit as well.
- **The sums that make a fact** (`State.add`, `push`) multiply facts by entries of a table within the limit. A result that is too long is noticed in the next round, at its first step. The sum itself isn't checked.
- **The number of operations.** Steps, rounds and facts are limited by step M30's settings, and the size of the request by nothing.

## 7. What this suggests

- **P1. Use 128 digits together with the allowance for divisors**, wherever a finder of step M30's kind is considered. Each limits what the other leaves open. M63 is the place to test them together.
- **P2. Prove Hadamard's bound for these tables**, if a client must know before the run that its request can't halt. Otherwise it isn't worth the work, since the check costs little.

All systems are generated. Nothing here says how large the numbers in users' queries are.

## 8. Checks, trusted inputs, and what is open

**Commands:** `scripts/m57/run.sh DIR` (about 15 minutes, after `lake build`, nearly all of it for the divisors on `thousands`).

| What | By |
| --- | --- |
| Each derivation and each point | the type of the reply, and `summary.py` again without Lean, from the rows in the file |
| The reply for each limit | `find_same`, and `summary.py` |
| The largest bounds and numbers | the finder itself, whose notes keep them |

**Timing:** one container with 4 cores and nothing else running, compiled Lean, the median of three runs for each request. The second run has the reverse order of ways.

**Run locally**, all with exit code 0, on Lean 4.36.0, on the base 7377f536: `lake build --wfail` (2,317 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m57/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M57Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the compiled runs also the compiler, and `summary.py` checks their evidence by other code.

**Open:** that the tables hold determinants, and so that the divisions are exact and Hadamard's bound holds. Both are measured here, and neither is used by a theorem.
