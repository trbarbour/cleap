# Report: step M105 ("no solution" carried through a stream of changes)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-867.md`, M105 (PR 928) · base: main 79ee97d7, Lean 4.36.0 · theory: `Cleap/Bridge/M105Carry.lean` · tests: `M105Tests.lean` · measurement: `scripts/m105` · trace: `doc/trace/M105.md`

**Step M89's evidence that a system has no solution can be carried to the next system, if it names the rows that it uses.** Then rows may be added, and the others may go or change. It is proved that such a reply is always true (`State.sound`).

- **In generated streams of edits 94% of these replies were carried over** (23,389 of 24,755), without a run of the driver. Where a row was dropped it was 79%, against 64% if the evidence names all rows.
- **Time:** 0.65 to 0.98 of step M94's reuse for edits, and 0.67 to 0.95 for systems that only grow. It saves most where most systems have no solution.
- **The surprise is step M53.** Its driver, run again each time, and one look at its last rows found more systems without a solution (32,077 moments against 28,890), and took less time than this step for the edits.
- **Ordinary stops stay step M52's own**, with the unknown, the row and the number (`State.stops`).

No rule, table, command or default is changed.

## 1. What is carried

| Design choice | Instead of | Why |
| --- | --- | --- |
| The evidence is a list of rows that have no solution by themselves (`Gone`) | step M89's chain of links | a chain is about one system. After a change its first link can be refused, although there is still no solution |
| The list has the rows that the chain uses (`Dead.core`) | all rows of the system | a row that isn't used can go. This is the smaller claim, but not the smallest possible |
| It is worked out when it is asked for | at once | a stream that only grows never asks |
| A used row is replaced by one that says as much up to a factor (`stands`) | equality only | so a stronger row or a multiple does no harm |
| A completion or a stop is kept only if the cleaned rows are the same | carrying it like evidence | step M94: a row more can turn a stop into a completion |
| The state's type names the rows that it is about (`State … rows`) | a record beside them | a reply for other rows is a type error |

| Theorem | Says |
| --- | --- |
| `core_mem`, `core_excl` | the rows named are rows of the system, and they have no solution by themselves |
| `State.sound` | "no solution" is true for the rows of the moment, however the state came about |
| `State.turn_gone` | the evidence stays under every change that keeps the rows that it names |
| `State.stops`, `State.goes` | a stop is step M52's own for the kept rows. The order comes to the end for them exactly if it does for the rows of the moment |
| `State.solution` | rows with a solution always have an ordinary reply |
| `drop_same` | a row that isn't among the cleaned ones can go, and these stay |
| `clean_clean` | step M78's cleaning twice is once, with the same order of rows |
| `resume_run` | the driver for rows that are clean already gives step M89's reply |

**A premise more is needed for a row that goes** than for one that comes. If it is among the cleaned rows, all rows are cleaned again, because it can have covered others.

## 2. The cases of the brief

The system is `a + 2 ≤ t`, `t ≤ s`, `s ≤ a + 1`, with `s ≤ t + 5` beside it. The evidence comes after two links and names the first three (`chain_gone`). All of this is checked by the kernel.

| Change | Reply | Test |
| --- | --- | --- |
| another order, a row twice | carried | `reordered` |
| **strengthened**: `a + 4 ≤ t`, or `2t + 1 ≤ 2s` | carried, with the old rows | `strengthened` |
| back from `a + 4 ≤ t` to `a + 2 ≤ t` | carried | `there_and_back` |
| **a premise that isn't used goes** | carried | `dropped_side` |
| **a used premise goes** | ordinary: a completion, and a solution is given | `dropped_mid` |
| **weakened** to `a + 1 ≤ t` | ordinary: a completion, and a solution is given | `weakened` |
| weakened from 4 to 3 | the old evidence ends, and a run finds a new one | `weakened_still` |
| `3t ≤ a` is added | carried. A new run would stop at the 3 | `added` |
| after that `t ≤ s` goes | the stop at the 3 is shown | `gone_stops` |
| **the cleaned rows don't change** | the stop stays, with its numbers | `stop_stays`, `stop_drop` |
| `t ≤ 0` is added to a stop | a completion | `stop_repaired` |

## 3. Replies in the streams

The requests are step M35's five sets. `grow` adds their rows one at a time. `edit` has seven changes for each request, one of each class. The order is from left to right, with at most 200 rows. The classes are equally frequent because I chose them so.

| Change after "no solution" | Moments | Carried, used rows named | Carried, all rows named | A new run finds it | Ordinary again |
| --- | ---: | ---: | ---: | ---: | ---: |
| a row more (`grow`) | 8,835 | 8,835 | 8,835 | 8,710 | 0 |
| a new row | 3,230 | 3,230 | 3,229 | 3,200 | 0 |
| the dropped row comes back | 3,592 | 3,592 | 3,587 | 3,527 | 0 |
| another order | 3,531 | 3,531 | 3,531 | 3,522 | 0 |
| a multiple of a row | 3,555 | 3,555 | 3,553 | 3,545 | 0 |
| stronger | 3,412 | 3,412 | 3,411 | 3,394 | 0 |
| **weaker** | 3,631 | **3,049** | 2,539 | 3,380 | 239 |
| **dropped** | 3,804 | **3,020** | 2,447 | 3,207 | 591 |

- **Carrying knows more than a new run** in 275 moments of both kinds, because a new row can stop the order. There was no moment in which it knew less.
- **The evidence is short.** New evidence in `edit` names 7,876 of 32,222 rows. In 2,678 of 4,965 cases it is one row, which a look at the rows would find again.

## 4. Time

Milliseconds of the compiled code for all streams of a set, median of five runs for each stream. `reuse` is step M94's proposal with step M89's driver, and forgets "no solution".

| Kind, set | New run | `reuse` | All rows named | **Used rows named** | Cleaned before looking | Step M53, last rows | Used against `reuse` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `grow`, `known` | 0.67 | 0.37 | 0.36 | 0.35 | 0.36 | 0.41 | 0.95 |
| `fresh` | 42.4 | 20.8 | 18.9 | 18.5 | 19.9 | 27.8 | 0.89 |
| `unit` | 65.8 | 43.7 | 38.3 | 37.2 | 38.2 | 35.0 | 0.85 |
| `sparse` | 121.0 | 82.0 | 62.6 | 61.2 | 63.5 | 47.7 | 0.75 |
| `difference` | 135.7 | 98.1 | 69.2 | 65.9 | 66.1 | 38.8 | 0.67 |
| `edit`, `known` | 2.35 | 1.80 | 1.73 | 1.74 | 1.77 | 1.34 | 0.97 |
| `fresh` | 101.8 | 77.8 | 83.1 | 75.9 | 83.5 | 71.5 | 0.98 |
| `unit` | 135.0 | 104.8 | 99.5 | 88.3 | 97.4 | 84.6 | 0.84 |
| `sparse` | 242.5 | 194.1 | 175.1 | 150.4 | 165.3 | 130.4 | 0.77 |
| `difference` | 209.4 | 177.0 | 126.3 | 115.5 | 114.5 | 57.5 | 0.65 |

- **By the rules fixed before, naming the used rows is recommended over `reuse`**, but for `edit` in `fresh` and `known` it is close: 2 or 3% are within what two runs differ. The largest loss of one stream was 0.11 ms.
- **`known` is from 201 runs.** In an earlier run of five its `edit` was at 1.02. `PROTOCOL.md` says why I repeated it.
- **I improved the comparison after the first run**, in which `fresh` was at 1.04. All rows are now asked for equality before any is compared up to a factor.
- **Naming all rows** isn't recommended: it was slower than `reuse` for `fresh`, and slower than naming the used rows in every set of `edit` but `known`, where they differ by 1%.
- **Looking before the cleaning** saves up to 9%, where rows that can't hold are there at the start. For `difference`, which has none, it makes no difference, and the rule fixed for it ("not slower in any set") is missed by 0.9% there.
- **The machine wasn't steady.** The same way took up to 1.5 times as long in another run. The ways take turns for each stream, so the comparison between them is safer than the numbers.

## 5. Step M53's last rows

This way runs step M53 on all rows in every moment without a solution yet, doesn't clean them, and names all rows as used.

- **It finds more**, 32,077 moments against 28,890 in `edit`, because it can take out an unknown with any coefficient. In 12 moments of `edit` step M89 finds one that it doesn't.
- **It took less time than this step in all sets of `edit`** and in three of `grow`, though nothing is kept between two moments but the evidence. For systems of this size cleaning costs more than the rows that it saves.
- **It has no protection against many rows but the limit.** Step M53's report has cases in which its number of rows grows fast, and they are rare here.
- **It doesn't name the used rows** (`last`), so it loses its evidence more often when a row goes.

## 6. What this suggests

- **P1. Where a stream uses step M52's driver, carry "no solution" with the used rows named.** Keep step M94's reuse for everything else.
- **P2. A step that names the used rows for step M53's chain.** It would join the way that finds the most and the way that loses the least. The proof here (`parents_ok`) covers only links with coefficients 1 and -1.
- **P3. Don't clean by habit.** For small systems, time a stream with and without it first.

## 7. Checks, trusted inputs, and what is open

**Commands:** `scripts/m105/run.sh DIR` (a minute and a half after `lake build`). `PROTOCOL.md` was fixed before the first run and says what was changed. `recorded.txt`, `first.txt` and `known.txt` have the output.

| What | By |
| --- | --- |
| The reply of a new run in each moment | Lean and a Python model, which agree in all 92,367 |
| The other ways have the same reply, or know "no solution" | `carried.py` |
| No solution where a way says so, for all rows and for the used ones | the theorems, and a search through small numbers |

**Open:** whether real streams have many systems without a solution, on which the whole saving depends; the smallest set of rows for the evidence; two rows that say together as much as a used one.

**Timing:** one container with 4 cores and nothing else running, compiled Lean.

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `import-bounds.py`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b`, `c` and `d`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m105/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M105Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel for the theorems and `M105Tests`. For the measurement also the compiler and the Python model.
