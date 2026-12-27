# Report: step M113 (one bound for a round against a check at each step)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-928.md`, M113 (PR 976) · base: main e5802be8, which has the steps M95 (PR 940) and M96 (PR 963), Lean 4.36.0 · proof: `Cleap/Bridge/M113Guard.lean`, `M113Round.lean`, `M113Look.lean` · tests: `M113Tests.lean` · measurement: `scripts/m113`, results in `recorded.txt` · trace: `doc/trace/M113.md`

**One look at the facts of a round can replace the checks at its pivots, with the same replies.** On small numbers the checks of step M92 cost 13.9% more instructions than a finder without checks, and with the look 0.5%. The look covered every round there. The finder with the look is proved to be step M92's finder: the same answers, evidence, stops and refusals (`mixed_find`).

- **Where the look says no, step M92's checks run**, for that round only. On long numbers with 256 bits it nearly always says no, and costs nothing that could be measured.
- **With 1,024 bits the look said yes in every round of all 6,800 requests.** Then the finder makes no check at a pivot at all, and it lost no answer.
- **A weaker contract, only for the tables, isn't worth it.** Its checks cost nearly as much, and the same room in the strict contract gives slightly more answers.

No rule, table, command or default is changed.

## 1. The look

Step M95 proved: if the absolute numbers of each fact have a sum below `2 ^ b`, then no table of the round has a number of more than `b · (n + 1)` bits, for `n` unknowns. Here this decides, before a round's first step, whether the round needs checks.

| Design choice | Instead of | Why |
| --- | --- | --- |
| Ask whether each sum is below a number that is fixed by the limit | working out the largest sum | the sum of a long row could itself be over the limit. The look takes each number off an allowance and stops where one doesn't fit, so **it makes no number of more than `b` bits** (`rests_fit`) |
| The look also tests what step M95 assumes: the rows' lengths, and that a fact with the name of an unknown says `0 ≤ y` | proving it of every fact of the finder | one pass over the facts, and the theorem needs no hypothesis |
| One finder, and what it asks is an argument (`Guard`), picked in each round (`Pick`) | a finder for each way | all six ways are one function, so a difference can only come from the checks |
| The first table isn't measured after a yes | both looks | the bound covers it |

## 2. Two contracts

| | All numbers | Only tables |
| --- | --- | --- |
| says | no number that an operation makes has more than `d` bits | no table that is kept has more than `d` bits |
| the check at a step | before it, from lengths (steps M57 and M92) | after it, on the new table |
| **the look** | needs `2 · b · (n + 1) + 1 ≤ d` (`room`), because products have twice the tables' length, and a difference 1 more | needs `b · (n + 1) ≤ d` (`keep`) |
| the finder with the look is the one without | `mixed_find` | `half_find` |
| the longest number on the way | `d` | **`2 · d + 1`, the first refused step included** (`stored_covered`) |

So the look for all numbers isn't used where only the tables are covered. The two contracts lie between each other: a run of the first that no table stopped is one of the second (`metered_kept`), and a run of the second that no table stopped is one of the first with `2 · d + 1` bits (`stored_kept`).

`mixed_covered`: step M92's bounds for every stage hold for the finder with the look, for every request. Its notes are of all operations that were done, also in rounds without checks.

## 3. The cases of the brief

| Asked for | Test |
| --- | --- |
| expensive row sums | `dear_row`: 40 numbers of 8 bits with a sum of 14. The look stops at the second one if it has 8 bits. `edge`: the largest sum that passes |
| a new objective | `objective_fits`: the row for `a + b`, added after a pivot, is covered by the same look |
| a restart | `restart`: the first round has no checks and brings a longer fact, so the second has them. `restarts`: four rounds without checks |
| the first rejected transition | `first_refused`: with 2 bits for the tables a step makes a number of 5 and is then refused |
| the weakened contract | `tables_more`: 11 bits are enough for the tables' contract, the other needs 12 |
| the look alone | `alone_loses`: it needs 31 bits where the checks need 12 |

## 4. The measurement

`scripts/m113/PROTOCOL.md` was fixed before the first run. The counts are machine instructions of whole processes, less those for reading the requests. No clock was used.

**One repair on the way.** My first look refused each fact with the name of an unknown, because I thought that the finder makes none. But a bound or a cut can give back `0 ≤ y` under its own name, and the look then failed after most restarts. The first run showed this. I repaired it, took new requests for all sets, and changed nothing else.

| Way, limit for the tables | Small numbers: answers of 3,000 | Instructions | Long numbers: answers of 3,500 | Instructions |
| --- | --- | --- | --- | --- |
| no checks | 2,993 | 0 | 3,237 | 0 |
| step M92's checks, 256 | 2,993 | +13.9% | 2,900 | -53.5% |
| **the look and these checks, 256** | 2,993 | **+0.5%** | 2,900 | -54.3% |
| the look alone, 256 | 2,993 | +0.5% | 1,244 | -87.1% |
| step M92's checks, 1,024 | 2,993 | | 3,237 | +14.0% |
| **the look and these checks, 1,024** | 2,993 | | 3,237 | **+0.7%** |
| only tables, 256 | 2,993 | +12.2% | 3,220 | +5.3% |
| only tables with their look, 256 | 2,993 | +2.1% | 3,220 | +2.6% |
| step M92's checks, 513 | 2,993 | | 3,234 | +11.6% |

The answers are of all requests, the instructions of the first 500 of each set. "Small" is coefficients up to 9, "long" up to 16, 40 or 64 bits. A limit of 256 bits makes the long sets cheaper because it ends the longest searches.

How many rounds the look covered:

| Requests | 64 bits | 256 | 1,024 |
| --- | --- | --- | --- |
| 3 to 5 unknowns, small numbers | 57.6% | 100% | 100% |
| with an equation, small numbers | 99.4% | 100% | 100% |
| up to 16 bits | 0.1% | 100% | 100% |
| up to 40 bits | 0% | 22.1% | 100% |
| up to 64 bits, up to 5 unknowns | 0% | 0% | 100% |
| guards times numbers of up to 60 bits | 0% | 0.8% | 100% |
| 8 to 12 unknowns, short rows, small numbers | 0% | 100% | 100% |

**The rules of the protocol, with 256 bits:**

- **The look is worth having: yes.** It had to save half of the checks' cost on small numbers, and saves 96%. On long numbers it could cost 1% more than the checks alone, and costs 1.8% less.
- **The weaker contract is worth naming: no.** It had to answer as much on long numbers as step M92's checks with 513 bits, the length that it can reach. It has 3,220 answers against 3,234, for 5.6% fewer instructions.
- **The look alone is good enough: no.** It loses 28% of the answers. **With 1,024 bits it loses none**, but the protocol had no rule for that.

Without Lean, each derivation and point was checked again. `mixed` agreed with `each` and `half` with `tables` in every field, as proved.

## 5. What this does and doesn't say

- **1,024 bits aren't enough for every request.** The look needs sums below 85 bits for 5 unknowns, and 39 for 12, and the finder may make facts of 128 bits. Where it says no, the checks are still needed for the contract.
- **The bound is for one round.** Each round looks again at all its facts. The looks could remember which facts passed, but at 0.5% that isn't worth its proof.
- **The requests are random**, not those of users.
- **The sums of the rounds and the last sum** keep step M92's checks in all ways.

## 6. Proposal

If the tables get a limit in production, take step M92's finder with the look. It is the same finder at nearly no cost, so the 16.5% that step M92 reported are no longer a reason against the limit. I suggest 1,024 bits: every answer of the finder without checks was kept, and the longest number is still bounded.

## 7. Commands and checks

`lake build Cleap.Bridge.M113Tests` runs all proofs and tests of this step. `scripts/m113/run.sh DIR` repeats the measurement in about an hour, most of it for the instructions. Axioms: at most `propext` and `Quot.sound`.

**Run locally**, all with exit code 0, on Lean 4.36.0, on the base e5802be8: `lake build --wfail` (2,853 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh`.
