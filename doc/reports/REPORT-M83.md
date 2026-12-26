# Report: step M83 (checks before both kinds of sum in the combined finder)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-754.md`, M83 (PR 811) · base: main 4099822e, which has the steps M63 (PR 797) and M66 (PR 774), Lean 4.36.0 · finder: `Cleap/Bridge/M83Sums.lean` · tests: `M83Tests.lean` · measurement: `scripts/m83` · trace: `doc/trace/M83.md`

**Give the last sum of a derivation a limit of its own, larger than the one for the rounds.** Step M63's search makes sums of rows in its rounds, for new facts, and one more at the end, where the table has a contradiction. With 64 bits for all of them, 834 of 1,947 answers on the held-out requests are lost. With 128 for the last sum alone it is 158, in the same time.

- **A larger limit for the last sum alone never loses an answer.** This is proved for all requests, limits and allowances (`final_more`), because the rounds don't depend on it.
- **Where nothing was refused, the finder is step M63's**: the same answer, evidence and work (`find_same`, `find_work`).
- **Refusals stand apart.** A stop says which sum was refused first in each half, and whether the search ended by itself, at the last sum, or in the check of the finished derivation.
- **The check of a cut needs only its fact**, and this is now proved (`cut_width`). Step M66's reason for it was wrong by one bit.
- **On requests with small numbers nothing is refused**, and the checks take 2% more machine instructions. Step M66's took 14 to 20% more time.
- **The limit of the rounds matters too.** A common limit of 128 loses 107, fewer than 64 with 128, and takes about a fifth more time on long numbers. With 128 for the rounds and 256 for the last sum 4 are lost, but I chose this pair after seeing the other results.
- **The second half makes 46% of its sums a second time.** The first half had made them from the same rows.

No rule, table, command or default is changed, and no limit is proposed for production.

## 1. The search

| Design choice | Instead of | Why |
| --- | --- | --- |
| One search with an interface for its states (`Engine`), and both halves as cases of it | a second copy of each half | one proof that a check which refuses nothing changes nothing (`rounds_follows`) serves both |
| The rounds hand over a contradiction as the terms of its sum | making the sum inside the rounds | so the rounds can't depend on the last limit, by their type |
| A sum that is refused is left out, and the search goes on | an immediate stop | other facts can still lead to an answer (step M66) |
| A cut is estimated from its fact | step M66's estimate for every sum | 90% of the sums are cuts, and step M66's check took a fifth of the time |
| The check of the finished derivation has the larger of the two limits | a third limit | it makes the sums of the rounds and the last one again |
| `Halt` with four cases, and the first refused sum of each half | one word for "too large" | the brief asks for oversized arithmetic apart |

| Theorem | Says |
| --- | --- |
| `opening_eq`, `rounds_eq` | with the last sum made as before, the two halves are step M63's |
| `gated_follows`, `rounds_follows` | where nothing was refused, the search with the checks goes the same way step by step |
| `gated_stuck` | where step M63's `stuck` holds, a cut changes no fact and no line, made or refused. So the early stop stays right |
| `finish_said` | **a replay that is completed gives the reply of step M23's check**, with the same derivation |
| `find_same`, `find_work` | the whole finder, if nothing was refused |
| `final_more` | an answer stays if only the limit of the last sum grows. It can come from the first half then instead of the second |
| `seek_excl`, `seekValue_excl`, `seek_result` | exclusions and points hold for the original term, with all limits |

## 2. How long a cut gets

A cut adds small multiples of `0 ≤ y` to a fact, so that a divisor divides all coefficients. Step M66's report says that this never makes a number longer than the fact has, "argued, not proved". **That is false.** The fact `-7a + 3b + 1 ≤ 0` has coefficients of at most 3 bits, and for the divisor 4 the cut's first coefficient is -8, with 4 bits (`longer`).

One bit more is right. `cut_loads` proves that step M66's full estimate for a cut is at most the larger of

- the length of the fact's largest coefficient plus 1, and
- the length of its constant.

So each product and each partial sum of the cut is within it (`cut_width`). **The hypotheses:** the fact has one coefficient for each unknown, and the divisor is between 1 and the largest coefficient. The finder tries no other divisor. Without that condition it fails (`beyond`: the divisor 1000 makes -1000 from -7).

## 3. Small cases

All by the kernel, in `M83Tests`:

| Case | Common limit | Separate limit |
| --- | --- | --- |
| **Only the last sum is too large** (`last_sum`): `1021a + 1 ≤ 1019b` and `1019b ≤ 1021a` | 8 bits: no answer, "the last sum needs 10". Nothing was refused in the rounds | 8 and 10 bits: excluded, in the first half |
| **Sums are refused, and the answer is found all the same** (`ends`): `nested` | 5 bits: excluded, with 7 sums refused | |
| The same with 4 bits | the last sum is refused as well | 4 and 5 bits: excluded |
| The same with 3 bits | the search closes for want of a refused sum | no limit for the last sum helps |
| **A fact was pushed out of a full list** (`displaced`): step M63's example | 4 bits: nothing refused, the same solution, and the fact did leave. 3 bits: refused, and the reply says so | |
| **A large multiplier before the common divisor is taken out** (`multipliers`) | the table's three multipliers are 999,966,000,289 each. With them the sum needs 60 bits. After the division they are 1, and 20 bits are enough | |
| **The check of a derivation isn't finished** (`replayed`) | at 9 bits it gives no verdict, at 10 bits step M23's. A wrong derivation is refused for its fault and not for its length | |

## 4. Answers

`scripts/m83/PROTOCOL.md` was fixed before the first run. All ways have dominance, 60 facts and 500 divisors for each half. `64+128` is 64 bits for the rounds and 128 for the last sum. Lost answers against the same search without limits:

| Set | Answers | 64+64 | **64+128** | 128+128 | 64+256 | 32+32 | 32+128 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `open`, `m33`, `m45`, `parts`, `tens` | 40,430 | 0 | 0 | 0 | 0 | 0 | 0 |
| `scaled` | 297 | 0 | 0 | 0 | 0 | 15 | 2 |
| `thousands` | 927 | 0 | 0 | 0 | 0 | 158 | 31 |
| `long` | 475 | 135 | 33 | 1 | 32 | 344 | 106 |
| `stretched` | 497 | 216 | 47 | 35 | 15 | 379 | 69 |
| `long2`, held out | 947 | 293 | 50 | 5 | 45 | 719 | 220 |
| `stretched2`, held out | 500 | 225 | 44 | 38 | 11 | 381 | 51 |
| `joined`, held out | 500 | 316 | 64 | 64 | 0 | 484 | 64 |
| **The three held out** | 1,947 | **834** | **158** | **107** | 56 | 1,584 | 335 |

- **No way gains an answer**, but for one request of `thousands` with 32 bits in the rounds. No two ways contradict each other.
- **With a common limit of 64 the last sum is the reason in 778 of the 834 cases.** With a limit of 128 of its own it is in 102.
- **The other 56 are lost in the rounds.** No limit for the last sum brings them back: `64+256` and `64+any` lose the same 56. 53 of them are solutions.
- **The replay never refused a sum.** By `cut_loads` a cut that passes its short check passes the full one too. That the whole replay can't refuse isn't proved.

## 5. Time

**Machine instructions of whole processes**, counted by valgrind, against the same search without limits. Every 10th request of the seven sets with small numbers (4,194), and every 3rd of the five with long ones (1,002):

| Requests | Step M63 | Without limits | 64+64 | 64+128 | 128+128 |
| --- | ---: | ---: | ---: | ---: | ---: |
| small numbers, nothing refused | -0.3% | 31.8 · 10⁹ | +2.2% | +2.2% | +2.2% |
| long numbers | -0.2% | 26.3 · 10⁹ | -0.8% | -1.2% | +2.2% |

**Time in the protocol's run**, the median of three runs for each request, all sets together:

| | Step M63 | Without limits | 64+64 | 64+128 | 128+128 |
| --- | ---: | ---: | ---: | ---: | ---: |
| all, seconds | 35.1 | 33.6 | 33.6 | 33.6 | 35.3 |
| `open`: median, 99%, most, in ms | 0.40, 9.0, 89 | 0.39, 9.4, 71 | 0.41, 9.8, 89 | 0.39, 9.3, 90 | 0.43, 9.8, 89 |
| `long2`: median, 99%, most, in ms | 0.05, 91, 183 | 0.04, 76, 124 | 0.05, 36, 72 | 0.04, 34, 67 | 0.05, 79, 153 |

- **The clock is uneven.** On `open` the last three ways do exactly the same work, and they differ by 6%. In a second look with seven more runs, the same way took between 20 and 28 seconds. That is why I counted instructions as well, after the first run.
- **Where nothing is refused the instructions decide**, since the work is the same: 2.2%, for any limit. The clock said 1 to 8% there in the second look.
- **On long numbers the clock and the count differ, and I believe the clock.** On those five sets together `128+128` took 21% more time than `64+128` in the first run and 32% more in the second look, and 23% more by the fastest of all ten runs of each request. It is 3.4% by instructions. Long numbers cost memory and division, which a count of instructions doesn't show.
- **With 64 bits in the rounds the slowest requests are faster.** On `long2` 99% are done in 34 to 36 ms instead of 76 to 79. The refused facts would have led to more long numbers.

**The rules, fixed before the first run:**

| Rule | Result |
| --- | --- |
| A separate limit pays: `64+128` brings back half of what `64+64` loses, for at most 5% more time | **yes**: 676 of 834, and 0.2% more time |
| It is better than a larger common limit: `64+128` loses at most 1% more answers than `128+128`, or `128+128` takes over 5% more time | **undecided**: it loses 2.6% more, and `128+128` took 5.1% more time over all sets, at the very edge of the rule. Without `open`'s noise it would be under 5% |
| The shortcut for cuts pays: `64+64` takes at most 5% more time than no limit | **yes**: 0.2% less by the clock, and 2.2% more instructions where nothing is refused |

**So the two limits answer two questions.** 64 bits in the rounds cost 56 answers that no last limit can bring back, and 128 bits cost next to none, for about a fifth more time on long numbers. And for each limit of the rounds, a larger one for the last sum brings back answers for no measurable time. `128+256`, run once on all sets but `open`, loses 6 answers in all, 4 of them held out.

## 6. Work that is done twice

A second program runs the same search with a note of each sum, and stops if its reply is another one. All sets together, without limits:

| | Sums |
| --- | ---: |
| made in the rounds of the first half | 1,371,476 |
| made in the rounds of the second half | 1,077,464 |
| of these, made before by the first half **from the same rows** | 494,215 |
| made again by the check, for 17,490 derivations | 18,978 |

- **The second half starts again from the guards**, so its first round makes the same bounds and cuts. A fifth of all sums is made twice.
- **The check is cheap.** It makes about one sum for each derivation again.
- **A refused last sum is met twice.** If the first half ends there, the second one meets a last sum of the same length and refuses it too, in 1,067 of 1,073 cases with `64+64` on the five sets with long numbers.

## 7. What has no limit yet

- **The simplex tables**, their numbers and the comparisons between them. Step M57's limit holds for single operations (its proved scope), and it isn't used here. Step M76 is about whole runs, and it isn't in this base.
- **The common divisor of the multipliers** (`lowest`). It works on the table's numbers before any check of this step (`multipliers`).
- **The points that are tried**, and the numbers of the request itself.
- **The number of sums** has step M63's limits: rounds, facts and divisors. The number of terms in a sum is at most the number of facts and unknowns.
- **Estimating** reads each coefficient of each row in a sum once more. For a cut it reads the fact.

## 8. What this suggests

- **P1. Use two limits where step M63's search is considered**: 64 or 128 bits for the rounds and more, such as 256, for the last sum. By `final_more` the larger second one can only help, and this sum is made once in the search and once in the check. The pair `128+256` should be tried on new requests first, since I chose it after the results.
- **P2. Use `cutBits` for cuts**, in step M66's finder as well.
- **P3. Stop when the last sum is refused in the first half**, or hand its terms over. The second half mostly repeats the refusal.
- **P4. Let the second half reuse the sums of the first.** 46% of its sums are there already. What that saves in time isn't measured.

All systems are generated. Nothing here says how long the numbers in users' queries are.

## 9. Checks, trusted inputs, and what is open

**Commands:** `scripts/m83/run.sh DIR` (17 minutes after `lake build`, if step M63's requests are there already), then `scripts/m83/again.sh DIR` (12 minutes) and `scripts/m83/count.sh DIR` (7 minutes, needs valgrind).

| What | By |
| --- | --- |
| Each derivation and each point | the type of the reply, and `summary.py` again without Lean, from the rows in the file |
| Without limits, step M63's reply, evidence and work on each request | `find_same`, `find_work`, and `summary.py` |
| A stop that doesn't say "wide" is step M63's | `find_same`, and `summary.py` |
| More room for the last sum loses nothing | `final_more`, and `summary.py` on five pairs of ways |
| No sum over the limit was made in the rounds | the second program, on every request |
| The finder itself, on small examples | Lean's kernel (`M83Tests`) |

**Run locally**, all with exit code 0, on Lean 4.36.0, on the base 4099822e: `lake build --wfail` (2,547 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m83/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M83Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the compiled runs also the compiler, and `summary.py` checks their evidence by other code.

**Open:** a proof that the replay never refuses, for which one needs that `pruned` keeps each row; and a proof that the table's divisions are exact, which would bound the multipliers.
