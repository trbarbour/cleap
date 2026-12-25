# Report: step M30 (derivations by bounds and rounding, found by program)

25 December 2026 · brief: `doc/TASK-LEAN-AFTER-562.md`, M30 (PR 588) · base: main d99d0331, Lean 4.36.0 · finder: `Cleap/Bridge/M30Bound.lean` · tests: `M30Tests.lean` · measurement: `scripts/m30` · trace: `doc/trace/M30.md`

**The finder has all four, and every other exclusion of set E as well.** One small program finds a derivation for each of the 452 requests of E without a result. Until now this took three finders and four derivations by hand.

- **Nothing that step M23 excludes is lost**, on the 1,773 requests of its measurement. This finder excludes 1,503 of them, and step M23 1,469. By step M26's list, Z3 and the points found here, the other 270 all have a solution.
- **It does as well on requests that it wasn't designed on.** Of 10,000 new systems of the same shape it excludes 5,806 and finds a solution for 3,814. It leaves 380 open, and Z3 has a solution for each of those.
- **It isn't complete.** On all 22,093 requests, Z3 says that 3 of the 1,140 that it leaves open have no solution. A small example is proved in Lean.
- **It is fast:** a median of 14 microseconds for a known request in compiled code, and at most 0.4 ms.
- **Nothing in it is trusted.** An exclusion has a derivation that step M23's check accepts, and a solution is checked on the guards.

No rule, table or default is changed by this step. Whether to use the finder in a command is a decision for later (section 5).

## 1. How it works

It keeps a list of facts, which are rows `Σ c · y + k ≤ 0`. At first these are the guards. Each round does three things:

| | Step | Becomes, in step M23's format |
| --- | --- | --- |
| 1 | Is there a sum of facts that no numbers satisfy? Then it is done. | the last line, a sum |
| 2 | For each unknown, the least upper bound that a sum of facts gives, rounded down | a sum and a division |
| 3 | Each fact, divided by 2, 3, … up to its largest coefficient. **The coefficients are rounded down as well**, not only the constant up | a sum with `0 ≤ y` for some unknowns, and a division |

A new fact is kept if no single fact implies it. Then the next round begins with all of them.

**Step 3 is what `E:669` and `E:8807` need**, as my trial in step M26 suggested: bounds on single unknowns aren't enough there. `E:669` in full (`e669_found`):

| Guard | Divided by 2 |
| --- | --- |
| `a + 2(c - b) ≤ 3` | `c - b ≤ 1` |
| `a + 3 ≤ 2(c - b)` | `c - b ≥ 2`, which contradicts it |

Step M23's report says that rounding coefficients down is possible in its format. Its search didn't do it.

**Where the sums come from:** the simplex method, on whole numbers with one common denominator. It walks from corner to corner of the region that the facts allow. **No unknown is eliminated**, so this is neither step M29's route nor the elimination of the steps M14 to M27.

**On the way it can meet a solution.** If a corner has whole numbers and satisfies the guards, the reply is that point.

**The finder has no request, no line and no bound of a request in it.** Its only numbers are the three limits: 8 rounds, 1,000 simplex steps and 60 facts. No run came to any of them.

## 2. What a reply says

`Reply` has three cases, and the evidence is part of the first two:

| Reply | Has | So, for the original term |
| --- | --- | --- |
| `excluded` | a derivation, with the proof that `M23Round.check` accepts it | no result (`seek_excl`), or not the requested value (`seekValue_excl`) |
| `point` | numbers, with the proof that they satisfy the rows | a result, in step M26's grammar (`seek_result`) |
| `stopped` | the reason: no new fact, or a limit | **nothing** |

**A stop can't be read as a solution, nor as its absence.** `stops` proves both sides with the same reason, "no new fact":

| Guards | The finder | In fact |
| --- | --- | --- |
| `A:4745`: `b + 2c + 8 ≤ 2a`, `a ≤ 2b + c`, `c ≤ 3a + b + 4` | stops | 6, 4, 0 is a solution |
| `3a + 4b ≥ 8`, `3a + 2b ≤ 7`, `3b + 2 ≤ 5a` | stops | there is none |

I haven't proved anything about the finder itself, not even that it finds each sum that exists. It found all of the 405 on set E that step M27 counts.

## 3. Measurements

`cases.py` makes five sets. The finder was designed while looking at set E, so the first three say little about other systems. The last two were drawn after the design was fixed, and it wasn't changed afterwards.

| Set | Requests | Excluded | Point | Stopped | Of these without a solution, by Z3 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Known: all of step M23's measurement | 1,773 | 1,503 | 214 | 56 | 0 |
| Permuted: E, with guards reversed or rotated, or unknowns reversed | 1,686 | 1,356 | 245 | 85 | 0 |
| Neighbours: E, with one guard one looser or one tighter | 6,634 | 5,042 | 1,282 | 310 | 1 |
| Fresh: drawn as E is, from another seed | 10,000 | 5,806 | 3,814 | 380 | 0 |
| Wide: coefficients up to 5, constants up to 20 | 2,000 | 1,128 | 563 | 309 | 2 |
| All | 22,093 | 14,835 | 6,118 | 1,140 | 3 |

- **Set E:** all 452 excluded, and 83 of the 110 with a result get a point. The other 27 stop.
- **Against step M23:** 34 more, all in E, and none fewer. These are the 34 for which step M26 needed the steps M24 and M25 and four derivations by hand.
- **Order doesn't matter for the exclusions of E:** all 452 are found in each of the three permutations. Which solvable requests get a point does change.
- **The four** are found with 7, 11, 8 and 9 simplex steps, in 3 lines each. By hand they had 3 or 5.
- **A looser guard can give the four a solution**, and then the finder has one: 10 of the 20 looser neighbours of the four. The other 10 are still excluded.

**Work**, for the known requests, and for the wide set:

| | Known: median, 99%, most | Wide: median, 99%, most |
| --- | --- | --- |
| Simplex steps | 3, 18, 37 | 3, 41, 109 |
| Facts, with the guards | 6, 15, 18 | 6, 29, 38 |
| Lines of a derivation | 1, 3, 7 | 1, 1, 7 |
| Microseconds, compiled, one run | 14, 128, 332 | 16, 732, 1,619 |

Of the 1,503 exclusions, 1,441 need no rounding, 61 need one round of new facts, and 1 needs two.

**Both kinds of new fact are needed.** In a Python version of the finder, outside the repository, the 452 become 445 without step 3 and 440 without step 2.

## 4. Checks of the evidence

| What | By |
| --- | --- |
| Each exclusion and each point, on the rows of the original term | the type of the reply, in every run |
| All 14,835 derivations and 6,118 points, on requests made again from the seeds | `summary.py`, without Lean |
| The 1,503 derivations of the known requests, read back from `found.tsv`, as theorems about the terms | Lean's kernel (`Replay.lean`, 47 seconds; median 29 ms, most 61 ms). A changed derivation is refused |
| The finder itself, on the 26 requests that step M26 left to a box or to work by hand | Lean's kernel (`last_four`, `boxes_too`) |
| Permuted guards, a neighbour with solutions, no upper bound, each limit, a wrong derivation and a wrong point | `M30Tests` |

## 5. What this suggests

- **P1. Compare this finder with the elimination before either goes into the command.** It finds all that step M27's combined finder is known to find on set E (405 sums), and 47 more by rounding. It also returns solutions. I didn't run the two side by side for time or for memory. A decision needs that, and queries from users.
- **P2. Close the rest by splitting.** Where the finder stops at a corner with fractions, it could try both sides of one unknown. That would settle stops of both kinds, but step M23's format has no case split. A box over the bounded unknowns, as in step M25, is one form that has a check already.
- **P3. Set E has done its work.** It is decided, and one finder has all its exclusions. More tuning on it would say nothing new.

## 6. Checks, trusted inputs, and what is open

**Commands:** `scripts/m30/run.sh DIR --z3` (seconds, and about a minute for Z3); `M30_REQUESTS=DIR/known.in lake lean Replay.lean` in `scripts/m30`.

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail` (2,162 jobs, on main 5d6c4c0c with this step); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m30/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M30Tests` and required for each theorem of `Replay.lean`. No hole, choice or audit exception.

**Trusted:** Lean's kernel. For the compiled runs, also the compiler, and `summary.py` checks their evidence by other code. **Observations from outside:** what Z3 5.5.0 says about the 1,140 stops.

**Open:** a proof that the finder finds every sum; systems much larger than these; and queries from users.
