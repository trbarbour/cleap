# Report: step M86 (a limit on the numbers in the check of a point)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-811.md`, M86 (PR 867) · base: main 01be3ec8, Lean 4.36.0 · module: `Cleap/Bridge/M86Point.lean` · tests: `Cleap/Tests/M86Tests.lean` · measurement: `scripts/m86`, with the protocol that was fixed first in `PROTOCOL.md` · trace: `doc/trace/M86.md`

**The limit works and is proved, but this check doesn't need it.** Step M50's check can be given a limit on every product and sum that it makes. It keeps each verdict and the first guard that refuses, and it says apart from a refusal that a number would be too long. The measurement argues against using it here: the check never makes numbers much longer than those it was given, and to estimate them takes longer than to compute them.

- **Every number made is within the limit**, however the check ends (`made_fits`).
- **A verdict is that of step M50** (`check_done`), and a limit that is high enough always gives one (`check_need`).
- **A sum has at most as many digits as its longest coefficient and its longest number together**, and a few more (`load_given`). So a limit on what is given already limits what is made.
- **Costs:** 5 to 9 ms more for a point with numbers of up to 1,000 digits, and up to 5 times the check at a million. To stop at the first guard saves 12 ms at most, and at a million digits it takes longer than the whole check without a limit.
- **Found on the way:** the kernel has no short way for `Nat.log2`. It took 0.1 s for 10,000 digits, and at 30,000 eleven runs didn't end in 60 s. `bits` gives the same number in 2 ms at 100,000 (section 4).

A study: no rule, table or command changes. **I suggest that none does.**

## 1. What a reply says

| Reply | Meaning |
| --- | --- |
| `done (value n)` | the guards hold, and `n` is the result; so the term derives it (`check_derives`) |
| `done (guard i)` | guard `i` is the first that doesn't hold |
| `done unread` | too few or too many numbers, or the result isn't a sum that the check reads |
| `wide place bits` | the sum at that guard, or the result, may need `bits` digits. **The point is neither accepted nor refused** |

The guards go in order, and a guard is estimated only when all before it hold. So a huge late guard can't hide an earlier refusal. The converse is stated too: where the reply is `wide` at guard `j`, no guard before `j` refuses (`check_first`), but a later one may, and step M50 would then name it (`early_wide`).

## 2. The estimate

Each sum is estimated from the lengths of its factors by step M66's `Column`: the longest product and their number, apart for each sign. No product is made for it. It covers every product and every running sum (`load_fits`), so cancellation doesn't hide them. It is at most 1 and the length of the number of terms above the longest product or constant (`load_tight`). A limit just above the real numbers can therefore still refuse, by two digits in the smallest test.

## 3. Adverse cases

Each is one theorem in `M86Tests`, evaluated by the kernel.

| Case | Reply |
| --- | --- |
| `2^1000 · a - 2^1000 · b` with equal `a`, `b` | `wide` below 1,020 digits, though the sum is 0; a result from there on |
| the same with `a` and `b` exchanged and different | the same estimate; then a result one way, guard 1 the other |
| a number or an input of 100,000 digits that nothing reads | it doesn't count, at a limit of 4 |
| the same with the coefficient 0, or a coefficient of 100,000 digits at the number 0 | it doesn't count |
| a guard with products of 2,000,000 digits after a guard that refuses | the refusal |
| the same after a guard that holds | `wide` at guard 2 |
| an input that isn't defined, beside a large product | the guard refuses, and nothing is multiplied |
| one digit below the need, and at it | `wide`; the verdict, which every higher limit keeps |

## 4. Time

The kernel's time for one equation, in milliseconds, the median of eleven. `chain` has four guards on three unknowns; in `scale` the coefficient is as long as the number.

| Digits | `chain`: no limit | with | stopped | `scale`: no limit | with | stopped | `Nat.log2` | `bits` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10 | 19.7 | 26.1 | 8.8 | 10.6 | 16.0 | 6.6 | 0.1 | 0.6 |
| 100 | 20.0 | 28.4 | 9.3 | 10.3 | 17.7 | 6.9 | 0.7 | 0.8 |
| 1,000 | 19.5 | 28.5 | 9.8 | 10.8 | 17.9 | 7.9 | 7.0 | 1.1 |
| 10,000 | 20.5 | 32.0 | 10.6 | 11.0 | 20.0 | 8.7 | 110 | 1.3 |
| 100,000 | 20.2 | 33.6 | 11.7 | 11.3 | 23.9 | 11.0 | | 1.7 |
| 1,000,000 | 21.5 | 71.7 | 30.4 | 20.9 | 98.7 | 49.2 | | 8.4 |
| 10,000,000 | 39.6 | 210 | 87.8 | 156 | 503 | 229 | | 27.0 |

**The rule fixed before is missed.** Up to 1,000 digits the limit costs less than 10 ms, as asked. Above, it may take three times as long, and at a million it takes 3.3 and 4.7 times.

`Nat.log2` halves the number once for each digit. `bits` halves the number of digits instead. Steps M57, M64, M66 and M77 measure with `Nat.log2`. For numbers of fewer than 100 digits, which are the usual ones there, that is as fast. If one of them is ever used on longer numbers in the kernel, `bits` can replace it, by `bits_eq`.

## 5. What the limit doesn't cover

- **Reading what is given.** The numbers stand in the statement, and an input that is a source value is counted (step M50). Step M91 looks at that.
- **Measuring.** A length costs what the table's last column says. It makes powers of 2 and quotients no longer than the number.
- **The numbers in the reply**, such as the estimate itself, and the comparison of the result with a claimed one.
- **The search** that proposes the numbers.
- `made` lists the numbers by the definition of the check. It is a model of the kernel's work and not a trace of it.

## 6. What I suggest

- **P1. No limit in this check.** Where a limit is wanted, put it on the length of the numbers that are given. By `load_given` it then holds for the sums too.
- **P2. `wide` as a reply of its own** is the form to keep, where a search does need a limit.

## 7. Checks

| What the brief asks | Evidence |
| --- | --- |
| Estimates before the guards are evaluated | `load`, `check`; `made_fits` |
| Agreement on completion, and the first bad guard | `check_done`, `check_first`, `check_more`, `check_need` |
| Over the limit apart from a refusal | `Reply.wide` |
| Cancellation, exchanged coordinates, an unread input, zero coefficients, a huge late guard | section 3 |
| Costs outside the bound | section 5 |

**Commands:** `lake build Cleap.Tests.M86Tests`, and `scripts/m86/run.sh DIR`, about two minutes. **Raw data:** `scripts/m86/times.tsv`. **Machine:** a cloud container with 4 processors and 15 GB, doing nothing else during the timing. **Axioms:** `propext` and `Quot.sound` at most. **First failure:** the estimate by `Nat.log2` didn't end on the tests with 100,000 digits.
