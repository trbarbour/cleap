# Report: step M92 (limits for tables, pivots, cuts and sums in one finder)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-811.md`, M92 (PR 867) · base: main 266c1de6, Lean 4.36.0 · finder: `Cleap/Bridge/M92Joint.lean` · bounds: `M92Stages.lean` · tests: `M92Tests.lean` · measurement: `scripts/m92`, results in `recorded.txt` · trace: `doc/trace/M92.md`

**Once the tables have a limit too, the limits for the sums hardly matter.** On 3,613 answers to new requests with long numbers, 256 bits for the tables with 128 for the rounds and 256 for the last sum lose 635, and a common 256 loses 621 in the same time. A common 128 loses 1,998, and a larger limit for the last sum brings back none of them. No last sum was refused in any run with a limit on the tables. A step of the simplex method asks for its room first.

- **Every number of the search now has a proved bound**, for each stage, in every run, with or without an answer (`find_covered`).
- **Where no table is refused, the finder is step M83's** (`find_sums`). Where nothing is refused it is step M63's (`find_same`).
- **The tables' checks cost more than the plan allowed**: 16.5% more machine instructions on requests with small numbers, and 14% of the answers on long ones. They are the only way so far to bound the tables, and they cut the longest searches.
- **On requests with small numbers nothing is refused**, not even with 64 bits for everything.

No rule, table, command or default is changed, and no limit is proposed for production.

## 1. The finder

| Design choice | Instead of | Why |
| --- | --- | --- |
| Step M83's one search for both halves, with step M76's checks in it | two copies | one proof of agreement serves both halves |
| Three limits, and the one for the last sum in a type of its own (`Inner`, `Caps`) | one record | the rounds can't depend on it, by their type, and `final_more` follows |
| A refused table ends its half. The second half still runs | skipping the unknown whose bound was refused | it is step M76's rule. After a halt inside a pivot sequence there is no finished table to go on with |
| A refused sum is left out | an end | it is step M83's rule: other facts can still lead to an answer |
| A new check of the row for a sum of unknowns | none, as before | it was the only part of a table that was made and used without one |
| The caller chooses what is noted | a second search for the counts | the proofs and the measurement speak of the same function |

After a halt, the second half has the simplex steps that were left **before** the refused run of steps. So both halves together can make up to twice the allowance.

| Theorem | Says |
| --- | --- |
| `rounds_plain`, `find_sums` | without a refused table: step M83's rounds and reply, whatever sums were refused |
| `find_same` | without any refusal: step M63's reply |
| `final_more` | more room for the last sum alone loses no answer |
| `seek_excl`, `seekValue_excl`, `seek_result` | exclusions and points hold for the original term, with all limits |

## 2. A bound for each stage

T is the limit of the tables, R the one of the rounds, F the one of the last sum, and n the number of unknowns.

| Stage | Bits at most | Checked, or follows |
| --- | --- | --- |
| a starting table, a pivot, a comparison of ratios | T | checked before it is made (steps M57, M76) |
| the row for a sum of unknowns, while it is made | **T + 1** | follows from the table. The row itself is then checked against T |
| the terms read off a table, their common divisor | T | follows |
| a sum of the rounds, and its division | R | checked before it is made |
| the division of a row that was there | the larger of T and R | follows |
| a point tried on the rows | 2T + the bits of n + 1 | follows |
| the last sum | F | checked before it is made (`final_fits`) |
| the replay | sums: the larger of R and F. All its lines: that or T | checked (`replay_fits`) |

`find_covered` proves the rows down to the point for every run of the whole finder. **Its hypothesis** is that each row has one coefficient for each unknown, and the rows of requests do (`all_covered`). A sum with a missing source makes no row, and has no numbers here.

**Where a cut uses its extra bit** (`cut_ledger`). A cut adds multiples of `0 ≤ y` to a fact and then divides. If the check lets it pass with limit L, then

1. the coefficients of the fact have at most L - 1 bits,
2. everything up to the undivided sum has at most L bits, and
3. after the division the coefficients have at most L - 1 bits again, and the check asks for no more of the new fact than it did of the old one.

So the bit is lent for the time before the division. For `7a ≥ 3b + 1` and the divisor 4, the 3 bits of -7 become 4 bits in -8, and then 2 in -2 (`lent`). In the measurement 577 of 293,042 cuts with long numbers used it.

**What keeps the divisor in its range** (`walk_range`). The loop tries the divisors from 2 to the largest coefficient of the fact, and no others. The check doesn't look at the divisor. A cut by 1000 of the same fact would make a number of 10 bits where the check asks for 4 (`beyond`).

**Exact division isn't used.** All bounds hold for the tables' divisions as they are written, with a remainder or without. Of step M87 only the lengths of the rows are used.

## 3. Small cases

All by the kernel, in `M92Tests`, with the limits as tables / rounds + last sum:

| Case | Limits | Reply |
| --- | --- | --- |
| **The guards alone are too long** (`refused_start`) | 9/40+40 | both halves halt at the starting table, which needs 10 bits |
| **A step is refused** (`refused_step`) | 10/40+40 | both halves halt at a step that asks for 21 bits |
| **The tables need more than the last sum** (`tables_first`), the same request | 20/20+20 | halt at the same step |
| | 21/8+10 | excluded. The last sum has room in 10 bits, and with 9 it is refused |
| **A refused sum doesn't end its half** (`refused_sum`) | 12/5+5 | excluded, after refused sums. With 3 bits the search closes without an answer |
| **The second half answers after the first one's halt** (`second_answers`) | 8/40+40 | a point |
| **Only the second half halts** (`second_halts`) | 11/5+5 | no answer. With 16 bits for the tables, a point |
| **The row for a sum of unknowns is too long** (`refused_objective`) | 2 | refused with 3 bits. The table is made by hand |

## 4. Answers and refusals

`scripts/m92/PROTOCOL.md` was fixed and committed before the first run, and all 7,800 requests are new. The reference is step M83's finder without limits.

**On the 4,000 requests with small numbers nothing is refused**, with any of the limits, and all 3,993 answers stay. The longest number that a step asks for there has 42 bits.

**Lost answers on the 3,800 requests with long numbers:**

| Set | Answers | any/128+256 | **256/128+256** | 256/256+256 | 128/128+128 | 128/128+256 | 64/64+64 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `long3`, up to 45 bits | 957 | 0 | 21 | 21 | 351 | 351 | 640 |
| `longer`, up to 70 | 863 | 39 | 255 | 254 | 499 | 499 | 720 |
| `stretched3`, factors up to 60 | 496 | 2 | 71 | 71 | 263 | 263 | 410 |
| `joined3`, a contradiction, up to 48 and 32 | 500 | 0 | 24 | 24 | 244 | 244 | 446 |
| `joined4`, the same, up to 64 and 48 | 500 | 2 | 101 | 101 | 369 | 369 | 496 |
| `huge`, one constant of 100 to 400 | 297 | 74 | 163 | 150 | 272 | 272 | 297 |
| **All** | 3,613 | **117** | **635** | **621** | **1,998** | **1,998** | 3,009 |

- **No way gains an answer, and no two ways contradict each other.**
- **128 bits for the tables make the limit of the last sum useless.** `128/128+128` and `128/128+256` lose the same number in each set. The first is step M83's advice turned round: there the last sum was the narrow place, because the tables had no limit.
- **14 answers go to the smaller limit of the rounds**: 13 in `huge` and one in `longer`.

**What was refused first**, in the 3,800 searches with long numbers. The second half runs only where the first one has no answer:

| First refusal | 256/128+256, half 1 | half 2 | 128/128+128, half 1 | half 2 |
| --- | ---: | ---: | ---: | ---: |
| none | 3,076 | 423 | 1,663 | 59 |
| the starting table of the first round | 139 | 139 | 258 | 258 |
| **a starting table after a restart** | 0 | 0 | 0 | 0 |
| the row for a sum of unknowns | 0 | 0 | 0 | 0 |
| a step | 547 | 600 | 1,879 | 1,923 |
| a bound of one unknown | 6 | 4 | 0 | 0 |
| a cut | 32 | 4 | 0 | 0 |
| a sum of unknowns | | 23 | | 0 |
| the last sum | 0 | 0 | 0 | 0 |
| the replay | 0 | 0 | 0 | 0 |

- **Restarts are not a problem.** Each round after the first builds its table anew from the guards and the new facts, and none of these tables was refused in any run, also not after another refusal. With 256/128+256, 1,061 of the 4,993 halves got to a later round.
- **A step is the usual reason.** Its check has to ask for about twice the length of the table, because it takes products before it divides.

**The gaps.** The smallest distance between the bound and the longest number that was made, in the same searches with 256/128+256:

| Stage | Bound | Smallest gap |
| --- | ---: | ---: |
| tables, steps | 256 | 0 |
| the row for a sum of unknowns | 257 | 16 |
| terms | 256 | 66 |
| sums of the rounds | 128 | 0 |
| **points** | 514 or 515 | **269** |
| **last sum, replay** | 256 | **7** |

- **The points' bound is about twice too large**, so a check for them would find nothing to refuse. The largest had 246 bits.
- **The replay never refused**, and it stayed 7 bits below its limit. That it can't refuse isn't proved.

## 5. Time, and the rules

| | any/any+any | any/128+256 | 256/128+256 | 256/256+256 | 128/128+128 |
| --- | ---: | ---: | ---: | ---: | ---: |
| long numbers, seconds in all | 18.3 | 15.6 | 6.2 | 6.2 | 0.6 |
| small numbers, 10⁹ instructions | 13.92 | 14.34 (+3.0%) | 16.71 (+20.0%) | 16.71 (+20.0%) | 16.71 (+20.0%) |

The seconds are the sum of each request's median of five runs. **Most of what the limits save there is the time of searches that they cut off.** I added a comparison of the requests that both ways answer, after the run. There 256/128+256 takes 14% more time than no limits at all (2,978 requests, 3.6 against 3.2 seconds), and 1% less than a common 128 (1,615 requests).

**The rules, fixed before the first run:**

| Rule | Result |
| --- | --- |
| The pair is better than a common 128: it brings back half of what `128/128+128` loses, for at most 5% more time | **no**: it brings back 1,363 of 1,998, but takes ten times as long. I set this rule badly, since a search that gives up at once is always fast. Where both answer, the times are equal |
| The pair is better than a common 256: it loses at most 1% more answers | **yes by the letter**: 14 answers, 0.4%. But it saves nothing either: the times differ by 0.4% |
| The tables' checks are worth having: at most 1% more lost answers than without them, and at most 5% more instructions | **no**, on both counts: 14% more, and 16.5% more |

**So a pair of limits for the sums isn't needed once the tables have a limit.** One number for all is simpler, loses no more, and takes no longer. Step M83's result stands for a search whose tables have no limit: there the pair loses 117 of 3,613.

## 6. What this suggests

- **P1. If the tables get a limit, use the same one for everything**, and 256 rather than 128.
- **P2. Make the check before a step closer.** It has to assume that the division saves nothing. Step M87 has proved that the divisions of steps M30 and M41 are exact, and the numbers seem to grow by about one starting length for each pivot. A bound by the number of pivots could give back many of the 518 answers that the tables' limit costs here, and could be cheaper than looking at each number.
- **P3. Don't add a check for points or for restarts.** Neither came near its limit.

All systems are generated. Nothing here says how long the numbers in users' queries are.

## 7. Checks, trusted inputs, and what is open

**Commands:** `lake build`, then `scripts/m92/run.sh DIR` (8 minutes, needs valgrind). It writes the new requests, runs all ways and prints `recorded.txt`.

| What | By |
| --- | --- |
| Each derivation and each point | the type of the reply, and `summary.py` again without Lean, from the rows in the file |
| Without a refused table, step M83's reply, evidence and work | `find_sums`, and `summary.py` on every such request |
| More room for the last sum loses nothing | `final_more`, and `summary.py` |
| Each number is within the bound of its stage | `find_covered`, and `Measure.lean` on every request with five of the limits |
| The finder itself, on small examples | Lean's kernel (`M92Tests`) |

**Run locally**, all with exit code 0, on Lean 4.36.0, on the base 266c1de6: `lake build --wfail` (2,659 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m92/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M92Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the compiled runs also the compiler, and `summary.py` checks their evidence by other code.

**Open:** a proof that the replay never refuses, and a bound for the tables by the number of pivots.
