# Report: step M70 (a contradiction before projection)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-726.md`, M70 (PR 754) · base: main cf83846a, Lean 4.36.0 · theory: `Cleap/Bridge/M70Before.lean` · search: `M70Probe.lean` · tests: `M70Tests.lean` · measurement: `scripts/m70` · trace: `doc/trace/M70.md`

**Look for a contradiction in the original rows, not after an elimination.** If step M23's rules can derive one from the last rows of any chain, they can derive one from the original rows (`derivation_back`). In 9,390 systems the finder excludes 5,425, and one short search excludes 5,366 of them.

- **The search is the first step of step M30's finder** (`probe_first`). A finder that comes first gains nothing from it. In front of step M46's finder it cost time in all but one of 20 comparisons.
- **In front of step M53's chain it saves 5 to 8% of the time** in three of the five sets, with every failed search counted. In the other two the saving is within the noise. No answer was lost.
- **The finder alone is faster still** than that chain with the search in front, in the same three sets. But the chain finds more points.
- **An exclusion says less than a completed chain about a system with solutions, and more about one without.** Section 2 has the exact difference.

No rule, table, command or default is changed.

## 1. The search

`probe divide steps n gs` asks whether multiples of the rows, none negative, add up to a row that can't hold. It runs the simplex method once with at most `steps` steps. With `divide`, each row is first divided by the common divisor of its coefficients and its constant is rounded. No row is deleted.

| Reply | Evidence | Says of the original term |
| --- | --- | --- |
| excluded | a derivation that step M23's check accepts | it has no total value (`probe_excl`) |
| point | numbers that satisfy the rows | it has a value (`probe_result`, for terms of step M26's grammar) |
| stopped | the reason | nothing |

`probe_first`: without the division every answer is the one of step M30's finder, with the same evidence, if that finder has at least one round and as many steps. With the division this isn't proved. On these requests the exclusions it added were all ones that step M46's finder has too, and of its points four were new.

## 2. What an exclusion says, and what a completed chain says

Let `R` be the original rows.

| | Accepted derivation for `R` | Completed chain from `R` to rows `S` |
| --- | --- | --- |
| Says | `R` has no solution | a visible tuple satisfies `S` exactly if hidden numbers exist that complete it to a solution of `R` (step M53, `outcome_iff`) |
| If `R` has no solution | answers | gives rows `S` without a solution. Someone still has to show that |
| If `R` has solutions | there is no such derivation | describes all visible values, with a way back to the hidden ones |
| Needs | no order, no column chosen | an order in which each link leaves rows only |

Between the two:

- **From the derivation to the chain** (`nothing_left`): no outcome of step M53 has a point, whatever its order, row limit and end. That includes chains that stalled.
- **From the chain to the derivation** (`derivation_back`): a derivation for `S` gives one for `R`. The chain needn't be complete. The proof goes through `Follows`, which is what step M23's rules can derive, without the lines (`derivation_iff`).
- **So an elimination never makes a contradiction derivable.** It can make it easier to find: a derivation for `S` can be shorter. How much longer the one for `R` is isn't bounded here.
- **What isn't claimed:** that every system without a solution has a derivation, or that a completed chain with an empty `S` leads to one. Both would need completeness of step M23's rules.

## 3. Small cases

| Case | Result (`M70Tests`) |
| --- | --- |
| `a ≤ 2t`, `3t ≤ b`, `2b + 1 ≤ 3a`: both orders stall with a condition on remainders | excluded by 2, 1 and 3 times the rows, in two steps (`stalls_chain`, `stalls_found`). One step isn't enough (`stalls_short`) |
| Its neighbour with a solution, `2b ≤ 3a` | a point (`loose_point`) |
| One sign changed, `-3t ≤ b` | no answer. The old multipliers are refused, and the system has a solution (`signed_open`, `signed_refused`) |
| The constant row `1 ≤ 0`, beside unknowns; `0 ≤ 0`; no rows | excluded without a step; points (`constant`, `empty`) |
| `2a = 7`, which needs rounding | open without the division, excluded with it (`odd_rounds`). `2a = 8` gets 4 (`even`) |
| `a = 2t` and `a = 1`, where only a sum can be rounded | open even with the division. Step M30's finder excludes it (`late_open`) |
| `s ≤ t`, `t + s ≤ a`, `1 ≤ s` | the chain says `a ≥ 2`, the search gives one point (`values`) |
| The same with `a ≤ 1` | the chain completes with seven rows and no verdict. The search excludes it, and so does `derivation_back` from the last rows (`still_rows`, `back_again`) |

## 4. Answers

`scripts/m70/PROTOCOL.md` was fixed before the first run. Each way has 1,000 simplex steps in all, failed searches included. The chain takes out all unknowns but the first in the written order, and then step M46's finder gets its last rows. "Search" is the one with the division and at most 10 steps.

Excluded, points and stops:

| Set | Finder | Chain, then finder | Search alone | Search, then chain |
| --- | ---: | ---: | ---: | ---: |
| `known`, 45 | 2, 32, 11 | 2, 34, 9 | 2, 24, 19 | 2, 34, 9 |
| `fresh`, 2,000 | 1,166, 741, 93 | 1,165, 772, 63 | 1,153, 506, 341 | 1,165, 773, 62 |
| `wide`, 2,000 | 1,153, 596, 251 | 1,152, 661, 187 | 1,140, 280, 580 | 1,152, 664, 184 |
| `m45`, 4,345 | 2,533, 1,570, 242 | 2,533, 1,664, 148 | 2,504, 1,073, 768 | 2,533, 1,666, 146 |
| `thousands`, 1,000 | 571, 75, 354 | 571, 126, 303 | 562, 51, 387 | 571, 126, 303 |

- **The chain added no exclusion**, as section 2 leads one to expect, and lost two (`R:344`, `S:2`). It added 261 points.
- **3,622 systems with a stalled chain are excluded by the search** with 100 steps. Of these chains 3,617 ended with a condition on remainders and 5 with too many rows.
- **The division added 34 exclusions** to the 5,332 of the plain search. The other 59 of the finder's need more rounds.
- **Ten steps are nearly enough**: 100 steps gave five exclusions and a point more, all in `m45`.

## 5. Time

Milliseconds of the compiled code for a whole set. Each request counts with its median of three runs.

| Set | Chain | Search, then chain | Saved | Finder | Search, then finder | Saved | Failed searches |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `known` | 1.23 | 1.18 | +0.05 | 1.42 | 1.42 | 0.00 | 19, 0.16 |
| `fresh` | 62.1 | 57.1 | +5.1 | 23.9 | 28.1 | -4.2 | 341, 2.3 |
| `wide` | 213.3 | 201.9 | +11.4 | 131.6 | 135.4 | -3.8 | 580, 3.6 |
| `m45` | 139.0 | 131.1 | +7.9 | 78.4 | 91.1 | -12.7 | 768, 6.9 |
| `thousands` | 2,070 | 2,064 | +5.8 | 2,382 | 2,389 | -6.3 | 387, 5.4 |

- **By the rule fixed before, the search is recommended in front of the chain**: with 5 and with 10 steps it saves time in all five sets and loses nothing. For `known` and `thousands` that shouldn't be leaned on. The saving is smaller than the spread between runs, and one of the three runs with 10 steps was slower.
- **In front of the finder it isn't.** The finder makes the same first step again.
- **The saving is small because the easy systems are cheap anyway.** In `wide` the chain spends 29 ms on the 1,420 systems that the search settles, and 184 ms on the 580 others.
- **With 2 steps too many searches fail**: 801 in `wide`, and `known` no longer gains.

## 6. What this suggests

- **P1. Ask the finder about the original rows first, and eliminate only for a point or for all values.** Then no separate search is needed. Step M55 saw the same for its cases of remainders, and `derivation_back` says why for rows.
- **P2. A method that eliminates first and has no finder in front should make this search**, with the division and 10 steps.
- **P3. After a stop of the finder, a chain can still give a point**, in 261 of 951 stops here. That is an order for M64 or M69 to look at, not a result of this step.

All systems are generated. Nothing here says how often a user's query is contradictory, and the saving depends on that.

## 7. Checks, trusted inputs, and what is open

**Commands:** `scripts/m70/run.sh DIR` (a minute and a half after `lake build`).

| What | By |
| --- | --- |
| Each derivation about the original rows, and each point | the type of the reply, and `summary.py` again without Lean, from the rows in the file |
| Each answer of the plain search is the finder's, with the same evidence and steps | `probe_first` for step M30's finder. `summary.py` for step M46's |
| No two ways contradict each other | `summary.py` |
| An exclusion after a chain | the type of the reply and step M53's `empty_iff`. `summary.py` only checks that no way has a point |

**Open:** how much longer a derivation gets on the way back; a proof that the division never loses an answer (none was lost here with 10 steps or more); other orders of elimination than the written one.

**Timing:** one container with 4 cores and nothing else running, compiled Lean. The second of the three runs has the reverse order of ways.

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m70/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M70Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the compiled runs also the compiler, and `summary.py` checks the evidence about the original rows by other code.
