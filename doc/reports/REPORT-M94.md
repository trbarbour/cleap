# Report: step M94 (failed searches used again after step M78's cleaning)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-811.md`, M94 (PR 867) · base: main dcb1d358, Lean 4.36.0 · theory: `Cleap/Bridge/M94Again.lean` · tests: `M94Tests.lean` · measurement: `scripts/m94` · trace: `doc/trace/M94.md`

**After step M78's cleaning a failed search may be used again if the cleaned rows are the same, and not if there are only more of them.** The first is proved (`seek_same`). For the second there is a smallest counterexample: no order takes `t` out of `2t ≤ a`, and with `t ≤ 0` added there is one.

- **The safe rule is cheap in a stream.** Compare each new row with the cleaned rows. If it changes nothing, every old reply stands, failure or not (`seek_idle`). This took 80 to 96% of the time where the rows of a system came one by one, and 59 to 75% where a complete system got further rows. It saved time in all 20 runs.
- **A table of old systems isn't worth it here.** It found little more, and was slower than no reuse in 10 of the 20 runs.
- **What does carry over to larger systems is a contradiction**, not a failure (`impossible_only`, `empty_more`).

No rule, table, command or default is changed.

## 1. What can be used again

"Failure" means: step M43's search tried everything with step M78's cleaner and found no order (`seek`, `seek_dead`).

| What is known of the new system | May the failure be used? | Limit on rows | Evidence |
| --- | --- | --- | --- |
| **The cleaned rows are the same**, in any order | yes | the same or a smaller one. Any limit, if the failure has no refusal for too many rows | `seek_same`, `goes_same` |
| Its rows include the old ones | **no** | | `no_inclusion` |
| Its cleaned rows include the old cleaned rows, two or more hidden unknowns | **no** | | `late_repair` |
| The same, one hidden unknown | yes | the same or a smaller one | `one_hidden` |
| Its rows include the old ones, and **both** searches use the weaker cleaner `sameOnly` | yes | the same or a smaller one | `same_reuse` |
| Each hidden unknown has a coefficient other than 0, 1 and -1 in the cleaned rows | not needed: no order can begin | any | `blocked_none` |

`sameOnly` divides the rows and leaves out one only for another with the same coefficients. It is the `same` of step M78's report.

## 2. Why more rows can help

- **At the start** (`repaired`): `t ≤ 0` covers `2t ≤ a`, and the 2 is gone. One old row and one new one is the least possible. A single row whose coefficients add up to at most 2 never fails, for constants from -3 to 3 (`smaller_goes`), and neither does one with a single unknown (`single_goes`).
- **After a link** (`late_repair`): `t + 2s ≤ a` fails. `s ≤ 0` leaves it in place, but once `t` is out it covers `2s ≤ a`. So comparing the cleaned rows at the start doesn't show that a repair is coming.
- **Under a limit on rows** (`cap_repaired`): a new row can cover several old ones, and then fewer rows are made. In step M35, without cleaning, that can't happen.
- **By a contradiction** (`never_failed`): `1 ≤ 0` covers everything, and every order comes to the end.

At random, with a row more (`trial.py`, 200,000 systems of up to five rows, a model in Python):

| Cleaned rows afterwards | One hidden unknown | Two hidden unknowns |
| --- | ---: | ---: |
| the same | 0 of 2,634 failures repaired | 0 of 8,168 |
| the old ones and one more | 0 of 800 | 187 of 6,115 |
| some old ones are gone | 742 of 1,107 | 1,806 of 3,748 |

## 3. Failure and contradiction

**A failure says nothing about solutions.** `2t ≤ a`, `s ≤ t` fails and has the solution 0, 0, 0 (`halves_holds`). Three theorems are about solutions, and they need no failure:

- `impossible_only`: if a divided row can't hold, it or another such row is all that is left after the cleaning, and the system has no solution. One look at the cleaned rows shows it.
- `impossible_out`: such a row after some links says the same of the original rows.
- `empty_more`: a system without a solution has none with more rows. So a contradiction can be kept for all larger systems, with any limit.

The two must be stored apart. `never` fails and is contradictory. With `1 ≤ 0` added the failure is wrong, and the contradiction still right.

## 4. A stream of rows

`scripts/m94/PROTOCOL.md` was fixed before the first run. The systems are step M35's, 7,045 in five sets. In `grow` a system starts with two guards and the others come one by one. In `retry` it is complete and five rows are added, one of each class. The classes are equally frequent by my choice, so look at each class rather than at the sum. The numbers are for at most 200 rows.

| | Rows added | Change nothing | After a failure | Of these: change nothing | Repaired |
| --- | ---: | ---: | ---: | ---: | ---: |
| `grow` | 28,964 | 10,207 | 3,537 | 916 | **296** |
| `retry`: a guard times 1, 2 or 3 | 7,045 | 7,045 | 1,349 | 1,349 | 0 |
| a guard with a smaller constant | 7,045 | 6,890 | 1,331 | 1,322 | 0 |
| two guards added up | 7,045 | 4,409 | 1,288 | 639 | **34** |
| a guard of another system | 7,045 | 3,451 | 1,327 | 418 | **104** |
| a guard with a larger constant | 7,045 | 3,172 | 1,377 | 350 | **71** |

- **The last column is what the false rule would lose**: 505 orders, after 8 and 3% of the failures.
- **Three quarters of the failures in `grow` had to be searched again**, and most failed again. No rule here saves that.
- **A smaller constant changed something only in systems that can't hold**, where one impossible row took another's place.
- **At most 6 rows** give the same picture: 303 and 257 repairs, after 3,831 and 9,813 failures.

**Controls**, 200 rows, both kinds together:

- **Greedy search:** 14,803 failures, and in 1,930 of these moments there was an order.
- **At most 2 links:** 56,537 stops, and in 54,718 there was an order.
- **`sameOnly` with reuse for all larger systems:** no failure was wrong for its own cleaner, but it finds an order in 52,605 moments and step M78's cleaner in 65,404. It is the quickest way in the sets with many failures and the slowest for `sparse`.

## 5. Time

Milliseconds of the compiled code for all streams of a set, median of five runs for each stream, everything included. `push` compares only the new row and searches each time. `idle` keeps the reply if nothing changed. `none` also stops when the rows can't hold. `lookup` asks a table for the whole set.

| Kind, set, limit | Clean anew | `push` | `idle` | `none` | `lookup` | Streams slower with `idle`, by |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `grow`, `known`, 200 | 0.66 | 0.45 | 0.43 | 0.43 | 0.51 | 25 of 43, 0.01 |
| `fresh` | 62.6 | 40.2 | 34.8 | 32.6 | 44.3 | 543 of 2,000, 0.97 |
| `unit` | 126.0 | 92.6 | 76.7 | 71.9 | 91.7 | 367 of 2,000, 2.81 |
| `sparse` | 206.8 | 145.8 | 118.6 | 110.8 | 145.5 | 341 of 2,000, 1.91 |
| `difference` | 91.9 | 66.0 | 61.4 | 63.0 | 75.6 | 297 of 1,000, 1.69 |
| `retry`, `known`, 200 | 2.78 | 1.31 | 0.93 | 0.94 | 1.20 | 6 of 45, 0.00 |
| `fresh` | 144.3 | 59.4 | 43.0 | 39.8 | 61.4 | 244 of 2,000, 0.51 |
| `unit` | 180.8 | 110.1 | 67.5 | 62.9 | 82.1 | 5 of 2,000, 0.01 |
| `sparse` | 301.8 | 191.7 | 112.8 | 106.2 | 133.3 | 2 of 2,000, 0.01 |
| `difference` | 196.4 | 118.8 | 80.9 | 80.9 | 106.6 | 5 of 1,000, 0.02 |

- **By the rule fixed before, `idle` is recommended for both kinds**: it took less time than `push` in all five sets with both limits. `lookup` isn't: it did in 3 of 10 runs for `grow` and 7 of 10 for `retry`.
- **Most of the saving isn't about failures.** An order that was found stands as well when nothing changes.
- **The largest single gain is not to clean everything again** (`push` against the first column). `clean_push` proves that it is the same.
- **I changed the program for `idle` after the first run**, since it compared a new row twice. Before that it took 0.86 to 1.10 of the time of `push` for `grow` and saved time in 6 of 10 runs. `PROTOCOL.md` has both.
- **The machine wasn't steady**: the sets of one limit were up to 1.8 times slower than the same ones in the first run. The ways take turns for each stream, so the comparison between them is safer than the numbers themselves.
- `lookup` lost most of its time in a few streams, probably where the table grows. I didn't look further.

## 6. What this suggests

- **P1. In a stream, keep the cleaned rows and the last reply, and use `pushNew`.** It needs no table, and is right for every search.
- **P2. Don't use a failure for a larger system** with step M78's or step M42's `pointwise` cleaner. Step M68's theorems are for the driver without cleaning and for `simple`.
- **P3. If something is to be kept for larger systems, keep contradictions.** In 22,207 of 78,277 moments the cleaned rows showed one before any search. Most of these systems are random, so real ones will have fewer.

## 7. Checks, trusted inputs, and what is open

**Commands:** `scripts/m94/run.sh DIR` (a minute and a half after `lake build`); `scripts/m94/trial.py` (five seconds).

| What | By |
| --- | --- |
| The cleaned rows of each moment | Lean and a Python model, which agree |
| Whether there is an order | Python again, for each moment and both limits |
| The ways give the same reply | `summary.py`, with all counts for the first four |

**Open:** which larger systems are safe with two or more hidden unknowns, short of a new search; a failure that records which rows stopped each order, so that only these need to be compared; whether real streams have many rows that change nothing.

**Timing:** one container with 4 cores and nothing else running, compiled Lean.

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m94/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M94Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel for the theorems and `M94Tests`. For the measurement also the compiler and the Python model.
