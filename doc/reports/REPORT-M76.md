# Report: step M76 (a limit on the numbers of a whole simplex run)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-754.md`, M76 (PR 811) · base: main ebae4568, which has step M57 (PR 750), Lean 4.36.0 · finder: `Cleap/Bridge/M76Loop.lean` · tests: `M76Tests.lean` · measurement: `scripts/m76` · trace: `doc/trace/M76.md`

**One more check per round turns step M57's limit for single operations into a limit for every table of a run.** The missing piece was the table that a round starts with. Step M57 never looks at its length.

- **Proved for whole runs** (`find_covered`): every starting table, every table after a pivot, and every product, difference and quotient on the way has at most so many binary digits. This holds for a run that ends in a reply and for one that halts.
- **Within the limit nothing changes.** A reply is step M30's with the same work (`find_same`), and step M57 gives it too (`find_m57`).
- **128 digits lose no answer** on step M57's 15,807 requests, and the new check costs 3% of the time. 64 digits lose 99 answers there, the same ones as in step M57.
- **The price is in requests with very long constants.** Step M57 answers some of them without computing with the long numbers. Of 1,400 such requests, 34 lose their answer with 128 digits and 146 with 64.
- **A halt says nothing about the request.** `M76Tests` has the same halt for one with a result and for one without.

No rule, table, command or default is changed.

## 1. What was missing

Step M57 checks each pivot and each comparison of ratios before it is done, and proves that these make no number over the limit. Two things can still be too long:

- **A starting table in a round that does nothing with it.** For `a ≤ 2^100` the corner 0 satisfies the guard at once. With a limit of 64 digits step M57 answers, and has passed over a number of 101 digits.
- **An equation that no operation multiplies.** The pivot's own equation is copied, and its length isn't in the bound.

| Design choice | Instead of | Why |
| --- | --- | --- |
| Check the starting table of each round, and prove the rest | measure every new table | a pivot that is allowed on a table within the limit leaves one within it (`pivot_covered`, from step M57's `pivot_size`). So one look per round is enough |
| A halt of its own, with the length found (`Halt.start`) | step M57's reason | a client can tell a request that is too long from a search that grew |
| Step M57's loops as they are, inside new rounds | copies of all loops | its theorems about them hold. Only the rounds are written again |
| Notes of a type that the client chooses, as in step M57 | an instrumented copy | the measured program is the proved one |

| Theorem | Says |
| --- | --- |
| `find_covered` | the guarantee above, for all requests, limits and numbers of pivots |
| `pivot_covered` | the step of its induction |
| `solve_refused` | a starting table over the limit is refused with nothing done, also if no pivot is allowed |
| `find_same`, `find_m57`, `find_more` | a reply is step M30's and step M57's, and a higher limit keeps it |
| `corner_fits`, `parts_fits` | the numbers of the corner, and the multipliers of a sum, are no longer than the table that they come from |
| `seek_excl`, `seekValue_excl`, `seek_result` | the replies hold for the original term |

## 2. What the limit doesn't cover

| Stage | What can be longer |
| --- | --- |
| `State.add`, `push` | the sum of facts that becomes a new line. Its factors are within the limit, and a product can have twice as many digits |
| `accept` | step M23's check, which works out the same sums again |
| `tryPoint` | the guards at a point: coefficient times coordinate |
| `cuts` | not a length but a number: one divisor for each number up to the largest coefficient (step M46) |

In the measurement none of these sums mattered: in all 9,162 exclusions the longest product in the evidence was within the smallest limit that lets the run through. The reason seems to be that such a sum gives back a line of the table. A proof needs that the table's divisions are exact, which step M57 left open.

**For the same reason no restart was ever refused.** 3,330 requests start a second round, and for 88 the new table is longer than the first. But none was longer than the largest bound of its run, and with twelve limits from 5 to 128 digits no request halted at a restart: an operation of an earlier round was always over the limit first. The check at a restart is still needed for the theorem, since nothing proved rules the case out. `restart_refused` shows it on a state made by hand.

## 3. Small cases

| Case | Result (`M76Tests`) |
| --- | --- |
| `a ≤ 2^100` and `a + 2^100 ≤ 0`, no pivot allowed, limit 64 | both refused with 101 digits. Step M57 lets both through (`refused`) |
| The same as requests | answered with 101 digits, halted with 100. Step M57 answers both with 64 (`price`) |
| Two equal guards with numbers of 41 digits | the products have 81 digits, the differences are 0, and the tables before and after have 41. The limit 83 lets the run through, 82 stops it before the pivot, and 40 at the start (`cancellation`) |
| `nested`, two rounds | 13 operations, answered with 12 digits. With 11 a halt after 3 (`cutoff`) |
| `ring`, one round | answered with 18, a halt with 17 |
| No pivot allowed | step M30's stop, if the table is within the limit (`pivots_too`) |

## 4. 64 and 128 digits

`scripts/m76/PROTOCOL.md` was fixed before these runs. The first four sets are step M57's. `constants` is new: small coefficients, and constants of 32 to 130 digits.

| Set | Requests | Answers without a limit | Lost with 64: step M57, here | Lost with 128: step M57, here |
| --- | ---: | ---: | ---: | ---: |
| `m33` | 10,162 | 9,250 | 0, 0 | 0, 0 |
| `m45` | 4,345 | 4,103 | 0, 0 | 0, 0 |
| `thousands` | 1,000 | 639 | 72, 72 | 0, 0 |
| `scaled` | 300 | 276 | 27, 27 | 0, 0 |
| `constants` | 1,400 | 1,195 | 757, 903 | 327, 361 |

- **The threshold is exact.** A limit halts a request exactly if its first table, a later one or one of its bounds is over it. That was so for all requests and both limits.
- **Time without a halt**, `m33` and `m45` together with 128 digits: 1.41 s in step M30, 1.70 s in step M57, 1.75 s here. So the check of the tables adds 3%, and all checks together cost 24%. With 64 digits, steps M57 and M76 differ by less than the noise.
- **Rule:** no answer lost on step M57's sets with 128 digits, and less than 5% of the time. The check is recommended with 128.
- **The simplex method alone**, on step M57's systems with 4 to 16 unknowns: where the coefficients are longer than the limit, all are refused at the start. Step M57 finds the corner in 3 of the 80 systems with 128 digits when the limit is 64. In all other cases both end in the same way.

## 5. What this suggests

- **P1. If a client needs a bound on memory or on the time of one operation, use this limit with 128 digits.** With it and the limits on facts and unknowns, the size of every table is known in advance.
- **P2. If a client only wants to avoid long computations, step M57's limit is enough**, and answers a few requests more.
- **P3. The sums are the next stage to cover** (section 2). M83 is planned for that.
- **P4. Exact division in these tables is worth a proof.** It would settle the sums, the restarts and step M57's open growth bound together.

All systems are generated. Nothing here says how long the numbers in users' queries are.

## 6. Checks, trusted inputs, and what is open

**Commands:** `scripts/m76/run.sh DIR` (about 5 minutes, after `lake build`). `scripts/m76/recorded.txt` is the output behind this report.

| What | By |
| --- | --- |
| Each derivation and each point | the type of the reply, and `summary.py` again without Lean, 15,463 different ones |
| The reply for each limit, in every field | `find_same`, and `summary.py` |
| The largest bounds and lengths | the finder itself, whose notes keep them |

**Timing:** one container with 4 cores and nothing else running, compiled Lean, five runs of each way, every second one in the reverse order, the median for each request. `thousands` ran once and isn't timed.

**Run locally**, all with exit code 0, on Lean 4.36.0, on the base ebae4568: `lake build --wfail` (2,467 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m76/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M76Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the compiled runs also the compiler, and `summary.py` checks their evidence by other code.

**Open:** that the divisions in the tables are exact, and with it a bound on the sums and a proof that no restart is refused.
