# Report: step M41 (rounded bounds on sums of two unknowns)

25 December 2026 · brief: `doc/TASK-LEAN-AFTER-625.md`, M41 (PR 654) · base: main ce1bb6e, Lean 4.36.0 · finder: `Cleap/Bridge/M41Pair.lean` · tests: `M41Tests.lean` · measurement: `scripts/m41` · trace: `doc/trace/M41.md`

**The ten requests that step M34 excluded by splitting have exclusions without a split, and the finder finds all ten.** It also excludes the one request that step M34 left open without a solution. All of this evidence is in step M23's format, and step M23's check accepts it.

- **What was missing** is small: in each round the finder also asks how large `y + z`, `y - z`, `z - y` and `-y - z` can be, and how small each unknown. It rounds the answer to a whole number.
- **The evidence is smaller.** For the ten requests the trees have 165 lines and name 538 rows, and the derivations 114 lines and 289 rows.
- **A tree still wins on 10 of the requests drawn or changed for this step**, with the same limit of 60 facts. With 100 facts the finder excludes these too. So no exclusion here is known to need a tree.
- **It finds nearly as many solutions as the splits**, 3,077 against 3,078 on step M34's sets and 10,969 against 11,010 on new ones.
- **One new request, `Q:22706`, stays open in every run**, with a tree and without. Z3 says that it has no solution. I have no evidence for it.

A stop never says that evidence doesn't exist. No rule, table, command or default is changed.

## 1. The finder

| Design choice | Instead of | Why |
| --- | --- | --- |
| Step M30's finder runs first and as it is | a changed copy of all of it | its answers stay, with their evidence (`find_keeps`) |
| The sum becomes one more equation in the simplex table, and step M30's `Tab.bound` finds its largest value | a second search for bounds | the multipliers of the guards come out in the same way, and nothing new has to be trusted |
| Coefficients 1 and -1, two unknowns | larger ones, or three unknowns | with up to 2 or 3 in a first trial, 8 and 6 of the 28 were excluded instead of 11, because the facts ran out |
| The corner reached after each bound is tried as a solution | bounds only | most requests that stop step M30 have a solution |
| The reply is step M30's type, whose exclusion carries an accepted derivation | a type of its own | an exclusion can't be returned without the check |

For `n` unknowns this is `n` lower bounds and `2n(n - 1)` sums in each round (`directions_length`), 45 for five unknowns. The limits are 8 rounds, 2,000 simplex steps and 60 facts. The steps are shared with step M30's part. The rounds begin again.

What is proved, for every request and all limits:

| Theorem | Says |
| --- | --- |
| `seek_excl`, `seekValue_excl` | an exclusion holds for the original term |
| `seek_of_derives` | a request with a result is never excluded |
| `seek_result` | in the grammar of step M26, a point gives a result of the term |
| `find_keeps` | what step M30 answers stays the same |

## 2. The examples by hand

| Example | By hand (step M34) | Found |
| --- | ---: | ---: |
| `stalled`: `3a + 4b ≥ 8`, `3a + 2b ≤ 7`, `3b + 2 ≤ 5a` | 5 lines | 5 lines |
| `last`: `E:8912` with its last guard one looser | 9 lines | 3 lines |
| `drifting`: an unknown without an upper bound, where step M34's finder splits for ever | a tree with one split | 5 lines |

**For `stalled` it finds the very sum that was missing**, `a + b ≤ 2`, if only sums are bounded. With the lower bounds it takes `a ≥ 2` and `b ≥ 1`, which are also enough. For `last` it finds `a < b`: four rows say `4a - 4b + 1 ≤ 0`.

## 3. The ten trees and the 18 open requests

Same limits: 2,000 simplex steps and 60 facts. The tree has 60 facts at each node, and 20 splits.

| Request | Tree: splits | Lines | Rows named | Steps | No split: lines | Rows named | Steps | Rounds | Facts |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `G:392` | 3 | 6 | 34 | 141 | 5 | 18 | 164 | 2 | 48 |
| `G:1596` | 1 | 30 | 95 | 164 | 19 | 57 | 373 | 3 | 60 |
| `I:8375` | 2 | 7 | 18 | 43 | 5 | 10 | 25 | 2 | 12 |
| `J:235` | 4 | 19 | 64 | 309 | 5 | 16 | 78 | 3 | 38 |
| `J:2328` | 2 | 11 | 30 | 87 | 9 | 20 | 86 | 3 | 38 |
| `J:3658` | 5 | 20 | 68 | 291 | 19 | 44 | 338 | 6 | 60 |
| `J:3705` | 6 | 13 | 47 | 343 | 7 | 17 | 68 | 3 | 26 |
| `J:4017` | 3 | 6 | 29 | 121 | 7 | 20 | 88 | 2 | 24 |
| `J:4467` | 4 | 43 | 122 | 352 | 31 | 72 | 492 | 7 | 60 |
| `J:4684` | 3 | 10 | 31 | 104 | 7 | 15 | 108 | 4 | 32 |

"Rounds" includes those of step M30's part. Compiled, the ten took 19 ms with trees and 22 ms without.

**The 18 open requests:** one is excluded (`last`, 3 lines), 15 get a solution, and 2 stop at 60 facts. Z3 has solutions for these two (`K:593`, `K:1141`), and with 100 facts the finder has one of them.

**Neighbours.** I loosened each guard of the eleven requests by 1 and by 3, which gives 114 requests. Step M30 leaves 69 of them open.

| | 20 splits | No split, 60 facts | No split, 100 facts |
| --- | ---: | ---: | ---: |
| Excluded | 42 | 43 | 48 |
| A solution | 21 | 21 | 21 |
| Stopped | 6 | 5 | 0 |

So all 21 that have a solution get one, and the other 48 have an exclusion.

## 4. More requests

Step M34's nine sets, and 110,000 new requests in four sets. **I chose the sums and the limits while looking at the 28 requests of section 3. The new sets were drawn after that**, and the finder wasn't changed for them.

| | Step M34's sets | | | New sets | | |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Requests | 50,093 | | | 110,000 | | |
| Left open by step M30 | 3,106 | | | 11,129 | | |
| | **Excluded** | **Solution** | **Stopped** | **Excluded** | **Solution** | **Stopped** |
| 20 splits | 10 | 3,078 | 18 | 55 | 11,010 | 64 |
| **Sums and lower bounds** | **11** | **3,077** | **18** | **52** | **10,969** | **108** |
| Sums only | 11 | 3,014 | 81 | 53 | 10,683 | 393 |
| Lower bounds only | 8 | 2,590 | 508 | 51 | 8,541 | 2,537 |
| Neither | 0 | 0 | 3,106 | 0 | 0 | 11,129 |
| Both, with 100 facts | 11 | 3,079 | 16 | 57 | 11,000 | 72 |

- **Lower bounds alone reach most exclusions** (8 of 11, 51 of 57). The sums add the rest, and most of the solutions.
- **"Neither" is step M30 with a second pass**, so the gain comes from the new bounds and not from more rounds.

| Time and steps for a request that step M30 leaves open | Median | 95% | Most | All |
| --- | ---: | ---: | ---: | ---: |
| Step M34's sets, 20 splits | 0.24 ms, 37 | 2.9 ms, 224 | 28 ms, 2,000 | 2,390 ms, 239,594 |
| Step M34's sets, no split | 0.27 ms, 31 | 1.9 ms, 164 | 19 ms, 1,092 | 1,733 ms, 164,844 |
| New sets, 20 splits | 0.48 ms, 46 | 3.5 ms, 298 | 48 ms, 2,000 | 11.7 s, 1,074,548 |
| New sets, no split | 0.40 ms, 38 | 2.4 ms, 207 | 33 ms, 1,686 | 8.3 s, 725,584 |

Both include step M30's part.

## 5. Where a tree still wins

Ten of the 107 requests that a tree excludes:

| Requests | At 60 facts | At 100 facts |
| --- | --- | --- |
| Neighbours `G:1596@1-1`, `@3-1`, `@3-3`, `J:3658@2-1`, `J:4467@3-1` | stopped at the limit of facts | excluded, 15 to 29 lines, 68 to 89 facts |
| New `Q:6443`, `Q:23542`, `S:4669`, `S:5561`, `S:9715` | the same | excluded, 17 to 25 lines, 70 to 100 facts |

- **The reason is the limit on facts, each time.** A sum of two unknowns adds many facts that don't help, and a split adds one row. On two of the ten the finder with sums only succeeds with 60 facts.
- **Sometimes the tree is shorter.** Of the 107 requests that both exclude (100 facts), the derivation has fewer lines in 87, as many in 5 and more in 15, for example 7 against 6 for `J:4017`. It names fewer rows in 105.
- **The other way round**, the finder excludes two new requests at which step M34's stops (`Q:25906`, `S:4698`), and `last` with six neighbours of it.
- **For solutions the splits are a little better** on the new sets: 89 requests get one only by splits, and 48 only without.
- **`Q:22706`** (three unknowns, with the equation `5a + 5b - 4c = 8`) stays open in all runs. I also tried it with 40 rounds, 20,000 steps and 300 facts. It may need a sum of three unknowns, or many more facts. That is a guess.

A stop is a stop at a limit, or at a round that brings no new fact. Neither shows that a tree is necessary. In theory a request without a solution always has a derivation by sums and rounding (a theorem of Chvátal and Schrijver, which isn't checked here), and it can be long.

## 6. What is refused

| Case | Reply |
| --- | --- |
| **An over-rounded bound:** `19a + 19b ≤ 62` gives `a + b ≤ 3`, and the line claims 2. Accepted, it would exclude a request that has the solution 2 and 1 | refused, with the row that does follow (`over_rounded`) |
| The right bound in its place | the next line no longer follows |
| Negative constants: `19t ≥ 20`, `19t ≤ 54`, `19t ≤ 57` | `t ≥ 2`, `t ≤ 2`, `t ≤ 3` (`ceilings`) |
| A divisor that doesn't divide a coefficient, or a derivation for another request | the line that fails (`wrong_lines`) |
| Each of the 116 derivations with its first division one too far, and with its first line gone | all 232 refused by the kernel (`Replay.lean`) |
| One simplex step, one round or some facts too few | stopped, with that reason (`limits`) |

## 7. What this suggests

- **P1. Where exclusions are wanted after step M30's stop, use this finder**, with the sums and the lower bounds. The evidence needs no new kind of certificate.
- **P2. Don't add trees to a command.** Step M34 proposed that only if this finder left exclusions open that matter. At 100 facts it leaves none of those that a tree gave.
- **P3. Raise the limit to 100 facts if exclusions matter more than time.** Over all requests the times are within a tenth of those with 60. But I measured only small systems, with at most five unknowns. The number of sums grows with the square of that.
- **P4. Forget facts that don't help**, before looking at sums of three unknowns. The limit on facts is the most frequent reason why a request without a solution stays open.

All systems are generated. How often users' queries stop step M30 isn't known.

## 8. Checks, trusted inputs, and what is open

**Commands:** `scripts/m41/run.sh DIR --z3` (about six minutes, after `lake build`); `lake lean Replay.lean` in `scripts/m41` (seconds).

| What | By |
| --- | --- |
| Each derivation and each point, on the rows of the original term | the type of the reply, in every run |
| All of them again, with the rows read from the file, and no contradiction between two runs | `summary.py`, without Lean |
| Step M30's answers are unchanged in every run, with the same evidence | `find_keeps`, and `summary.py` |
| The 116 derivations of `gained.tsv`, as theorems about the terms (11 of step M34's sets, 48 neighbours, 57 new) | Lean's kernel (`Replay.lean`; median 43 ms, most 108 ms) |
| The finder itself, on the small examples | Lean's kernel (`M41Tests`) |

**Timing:** one container with 4 cores (Xeon, 2.1 GHz) and nothing else running, compiled Lean. For each request the median of three runs, the second in the reverse order of finders.

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail` (2,264 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m41/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M41Tests` and required for each theorem of `Replay.lean`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the compiled runs also the compiler, and `summary.py` checks their evidence by other code. **From outside:** Z3 5.5.0, on the requests that stay open in all runs.

**Open:** no theorem says when the finder succeeds. `Q:22706` has neither evidence nor a proof that none is near.
