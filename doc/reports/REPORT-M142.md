# Report: step M142 (what to keep of "no solution" while a system is edited)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-1033.md`, M142 (PR 1147) · base: main b19ded70933e805712f383c5b68402905aaaf960, Lean 4.36.0 · theory: `Cleap/Bridge/M142Edits.lean` · tests: `Cleap/Tests/M142Tests.lean` · measurement: `scripts/m142` · trace: `doc/trace/M142.md`

**Keep the names of the rows at once, and a derivation from the first time that someone asks for one.** I call this way `both`. It is about as good as the better of the two for each workload, so nobody has
to say beforehand which one it is.

| Someone asks for a derivation | Time, a new run each time = 1: names | derivation | **both** |
| --- | ---: | ---: | ---: |
| never, only yes or no | 0.65 | 0.73 | **0.64** |
| at 10% of the moments | 0.66 | 0.68 | **0.65** |
| always | 0.71 | 0.49 | **0.50** |

- **Lost answers:** a new run each time misses 1,808 of 58,322 contradictions (3.1%) that some way knows. `both` misses 100, and 23 if someone always asks.
- **Memory** for a contradiction: 0.4 to 0.6 KB for names, up to 1.5 KB for a derivation, up to 1.6 KB for both.
- **Step M130's displaced seed** costs step M51 its answer. A kept derivation stays (`M142Tests.seed`, `seed_beside`).
- **Two rules fixed before were not met.** One of them was missed by `both`: 1.058 for a limit of 1.05, in one set and one run. Section 4 has them all.
- The gain is small in absolute terms: a stream of 17 to 21 moments takes 0.07 to 0.15 ms, and at most 3.2 ms.

No rule, table, command or default is changed. No command keeps anything through edits today.

## 1. The ways

| Way | What is kept | A derivation, when someone asks |
| --- | --- | --- |
| `fresh` | nothing. Step M53 runs after every edit | from the outcome |
| `names` | the names of the rows, by their places (step M125) | after a run from its outcome, else by step M53 on the named rows alone |
| `how` | a derivation about the named rows only (step M114's `short`) | the kept one |
| `both` | the names, and the derivation as soon as there is one | the kept one if there is one |

After an edit each looks at the edited row only. Names stay if the row says at least as much as before. A derivation stays then as well, and otherwise it is worked out again with the new row and
checked. A row that isn't named may do anything.

| Theorem | |
| --- | --- |
| `Short.shown` | **a kept derivation is one for all rows of the moment.** Step M23's check accepts it, by proof |
| `Short.turn`, `turn_other`, `turn_level` | what an edit does. If the row keeps its coefficients, the derivation is lost only if its end holds now |
| `ofOutcome`, `ofNames`, `Short.among` | a derivation from an outcome, and from names |
| `both_stays` | both stay as long as one of them does |
| `State.sound`, `State.finds` | "no solution" is always true, and nothing is missed that a new run finds |
| `State.excl_term` | so the original term has no value |

| Design choice | Instead of | Why |
| --- | --- | --- |
| The reply's type is a derivation **that the check accepts** for the rows of the moment | a derivation with a test | a stale one can't be passed on |
| Rows are known by their places | by what they say | after `turns` the same row stands somewhere else, and copies stay apart |
| A run for the names is on the named rows alone | on all rows | these are few, and all rows are tried only if this finds nothing |
| Names at once after a run | when an edit wants them | step M125: it takes the same time, and the outcome is 5 to 19 times as large |

## 2. The cases of the brief

All of this is run by the kernel.

| Case | What happens | Test |
| --- | --- | --- |
| one row gets weaker, goes, comes back stronger, is itself again | the four ways, step by step | `same_place` |
| a row that isn't named changes and goes; a named one times two | all stays | `unused` |
| too weak | nobody keeps a wrong "no solution" | `too_weak`, `refused` |
| **a new run stops at its limit** | the derivation knows a weaker row, the names know a multiple, `both` knows each | `weaker`, `multiple`, `not_asked` |
| **step M130's seeds**, `0 ≤ 0` and `b ≥ 1` | step M51 loses the answer with 3 and 4 facts. The kept derivation stays, also when another row goes | `seed`, `seed_beside` |
| the same seeds for step M53 | it has no places that a seed could take, and finds the answer again | `seed_again` |
| no derivation at all | beside a condition on remainders there is none, for any way | `no_derivation` |
| **names without a derivation** | the names stay, but step M53 finds nothing for them any more | `names_only` |

## 3. The measurement

Seven sets with 2,983 requests, one of them (`held`) drawn for this step. Four kinds of edits, with at most 200 rows on the way, and two of them again with at most 20. Compiled code, median of five. Who gets a
derivation replays it with step M23's check, and that is in the time. **The two workloads are apart in all tables.**

**Yes or no only (0%). Time, `fresh` = 1, smallest and largest of the seven sets:**

| Edits | `names` | `how` | `both` | `how` against `names` |
| --- | --- | --- | --- | --- |
| `turns`, the brief's | 0.61 to 0.84 | 0.68 to 0.97 | 0.61 to 0.84 | 1.12 to 1.20 |
| `seeds` | 0.57 to 0.76 | 0.60 to 0.81 | 0.57 to 0.76 | 1.04 to 1.09 |
| `edit`, step M125's | 0.53 to 0.69 | 0.65 to 0.81 | 0.52 to 0.69 | 1.13 to 1.25 |
| `grow`, only stronger | 0.35 to 0.58 | 0.44 to 0.66 | 0.35 to 0.58 | 1.13 to 1.25 |

**Certificates. The same:**

| Edits | 10%: `names` | `how` | `both` | 100%: `names` | `how` | `both` |
| --- | --- | --- | --- | --- | --- | --- |
| `turns` | 0.65 to 0.86 | 0.65 to 0.93 | 0.64 to 0.86 | 0.75 to 0.90 | 0.50 to 0.70 | 0.52 to 0.72 |
| `seeds` | 0.58 to 0.77 | 0.56 to 0.77 | 0.55 to 0.76 | 0.62 to 0.81 | 0.38 to 0.59 | 0.39 to 0.60 |
| `edit` | 0.54 to 0.71 | 0.60 to 0.76 | 0.53 to 0.71 | 0.58 to 0.77 | 0.39 to 0.57 | 0.39 to 0.57 |
| `grow` | 0.38 to 0.60 | 0.40 to 0.62 | 0.38 to 0.60 | 0.44 to 0.70 | 0.25 to 0.46 | 0.27 to 0.47 |

The small objects follow the time within a few hundredths, and are in `recorded/summary.txt`.

**Lost answers and missing derivations** (`turns`, `seeds` and `edit` together, 164,065 moments; 58,322 contradictions are known by some way):

| | `fresh` | `names` | `how` | `both` |
| --- | ---: | ---: | ---: | ---: |
| not known, nobody asks | 1,808 | 100 | 156 | 100 |
| runs on all rows, nobody asks | 164,065 | 115,322 | 114,310 | 115,322 |
| no derivation, someone always asks | 216 | **373** | 238 | 286 |
| **known and replayed, someone always asks** | 56,298 | 57,849 | 57,928 | **58,017** |

- **Names and derivations survive different edits.** After a row got weaker 72 to 79% of the names stay, and 88 to 92% of the derivations. After a row was multiplied all names stay, and 78% of the derivations.
- **More missing derivations is no loss here.** `fresh` has fewer because it doesn't know these contradictions at all. Two reasons are left, and both have a test: a condition on remainders, and names whose rows
  got so much stronger that step M53 ends with two rows about its last unknown instead of a contradiction.
- `both` can know less than `names`, in 16 moments if someone always asks: when only its derivation is left, and the next edit takes that.

**With at most 20 rows** a new run each time misses 1,996 of 34,542 contradictions (5.8%), `names` 117, `how` 5. After a seed was added `fresh` has 3,394 of 3,712, the others all.

**Memory at the start, less a run that keeps nothing:**

| | `names` | `how` | `both` |
| --- | --- | --- | --- |
| KB for a contradiction | 0.35 to 0.56 | 0.96 to 1.45 | 1.14 to 1.56 |
| numbers | 13 to 16 | 24 to 29 | 36 to 44 |

**The tail.** Among the streams where `fresh` takes 0.1 ms or more, the 95th percentile of `both` against `fresh` is 1.03 to 1.07. With `both` 26 to 28% of the streams are slower
than with `fresh`. In nine of ten of these there is never a contradiction, and every way does the same. The largest loss is 0.28 ms, for `names`, and 0.12 ms for `both`. The largest gain is 3 ms. No median loss is near 100 ms.

## 4. The rules fixed before

For `turns`, `seeds` and `edit` in each set, 21 ratios for each rule.

| Rule | First run | Second run |
| --- | --- | --- |
| R1, yes or no: `names` at most 0.90 of `fresh` | met, 0.84 | met, 0.85 |
| R2, yes or no: `names` at most 0.95 of `how` | **not met** in 2 of 21, 0.965 | not met in the same 2, 0.973 |
| R3, always: `how` at most 0.90 of `names` | met, 0.78 | met, 0.78 |
| R4, `both` at most 1.02 of `names` at 0% | met, 1.00 | met, 1.00 |
| R4, `both` at most 1.02 of the better one at 10% | met, 1.01 | met, 1.02 |
| R4, `both` at most 1.05 of `how` at 100% | **not met** in 1 of 21, 1.058 | met, 1.048 |
| R5, the 95th percentile at most 1.10, for each way | **not met** by `how` at 0% and 10% and by `names` at 100%, up to 1.18 | not met by the same, up to 1.23 |
| R6, at most 10 KB | met | met |
| R7, `how` and `both` leave no more requests without a derivation than `names` | met | met |
| R0, the same counts and objects, ratios within 0.03 | | met, within 0.016 |

**By the letter `both` isn't recommended**, because the protocol wanted all of R4 and R5. I recommend it nevertheless:

- **R4** is missed by 0.008 in one set of one run. The reason is known: with a contradiction found while someone asks, `both` works out the names too, and `how` doesn't.
- **R5** was written for each way. `both` meets it in all nine cases, in both runs. The ways that miss it are the other two.

## 5. What this suggests

- **P1. If something keeps "no solution" through edits, take `both`.** For yes or no alone it is step M125's `eager`, with the same runs. It needs no switch for the workload.
- **P2. For guards that only get stronger** no edit takes the names away, and a run is needed only while there is no contradiction. The review of PR 1147 wants nothing worked out there until someone asks. This wasn't measured
  again: step M125 found that it saves 2 to 5% in such streams, and keeps the whole outcome for it.
- **P3, not tried:** a derivation can go through an edit that takes the names away, and the names could then be read off it again. That should close the 16 moments above.

## 6. Checks, and what is open

**Commands:** `lake build Cleap.Tests.M142Tests`; `scripts/m142/run.sh DIR` (3 to 4 minutes after `lake build`); `scripts/m142/evidence.py scripts/m142/recorded` reads the recorded run again. That folder has the time and the
objects of every stream and what happened at every moment. `PROTOCOL.md` was committed before the first run.

| What | By |
| --- | --- |
| "no solution" is true, the derivation is accepted | `State.sound`, `Short.shown`; in the runs also step M23's check, for each derivation |
| nothing is missed that `fresh` finds | `State.finds`, and `evidence.py` at every moment |
| the kernel | all of `M142Tests` in 4 seconds, imports with it. No command was timed, since none does this |

- The requests and edits are generated. How often real edits come back to the same place isn't known.
- The order of the unknowns is step M125's, which leaves the first one. With all of them in the order step M53 would find some of the contradictions that `fresh` misses here, and `fresh` would look better in coverage.
- Memory was measured at the start of the streams. A kept derivation keeps its number of lines through edits, but its numbers can grow.
- **First unmet obligation:** nothing proves that step M53 finds the contradiction again on the named rows alone. `no_derivation` and `names_only` show that a derivation from names can fail, so `names` needs a reply without one.
