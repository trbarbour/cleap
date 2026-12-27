# Report: step M119 (divisions that stay done after a deletion)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-976.md`, M119 (PR 1017) · base: main d4b040b4e08da41f331411834f5893cb8300a5ec, Lean 4.36.0 · theory: `Cleap/Bridge/M119Retry.lean` · tests: `Cleap/Tests/M119Tests.lean` · measurement: `scripts/m119` · trace: `doc/trace/M119.md`

**Step M51's finder divides each active fact by each number up to its largest coefficient, in every round. A division that was tried stays superfluous as long as an active fact implies its row.** So a deletion can hurt only the attempts that the deleted fact had made superfluous. That is proved, and so is that the search without them gives the same reply, the same evidence and the same facts (`rounds_same`, `resume_same`).

- **77% of the attempts are still good after an edit** (75,258 of 97,370 with 60 active facts). Clearing everything throws them away. The search then looks at half as many divisions.
- **It doesn't save time.** Keeping the attempts takes 2 to 17% more time than clearing them, because a division of a small row is cheap and the bookkeeping isn't. **I don't recommend it for step M51's finder.**
- **Without a rule the search goes wrong.** Keeping the old table as it is changes the facts at the end in 157 of 4,020 cases and the reply in 3 of them. A table that goes by the place of a guard changes the facts in 554 and the reply in 41.
- **Looking before dividing helps by itself.** This step works out the row first and asks if it is new, before it writes a line of the archive. With an empty table that takes 2 to 6% less time than step M51 with 60 facts, and 4 to 24% less with 15.

No rule of the library, table, command or default is changed.

## 1. What a deletion does

An attempt has the contents of the fact, the divisor, and the row that made the division superfluous (`Attempt`). It stands if some active fact implies the divided row.

| What goes | What happens to the attempts | Proof |
| --- | --- | --- |
| **the fact that was divided** | nothing. They are still true if the fact comes back | `stands_premise` |
| a fact that dominance pushes out | nothing: the new fact implies all that the old one implied | `stands_over` |
| **a fact that implies the divided row** | the attempt falls, unless another active fact implies it too | `stands_without` |
| a guard of the request | what was derived from it goes, and then the line above decides | `edit_good` |
| anything, at the limit of facts | an attempt for which there was no room is never noted | `M119Tests.no_room` |

| Rule after a deletion | Keeps | Proof |
| --- | --- | --- |
| `clear` | nothing | |
| `named` | the attempts whose noted row is still an active fact | `settle_stands` |
| `exact` | all that stand | `exact_iff` |

| Design choice | Instead of | Why |
| --- | --- | --- |
| The table goes by what a fact says | the guard's place or the line's number | the row of a division depends on nothing else (`cut_gives`). A place can have another guard later |
| An attempt carries the proof that its row makes the division superfluous | a bare pair | an attempt can't be filed under another fact: that is a type error |
| Within a search the table is only looked at after an eviction | after every new fact | dominance can't hurt it |
| After an edit every line of the archive is worked out again from its moved sources | renumbering | step M23's check accepts the result (`replay_ok`), and a line is lost only with a source (`replay_lost`) |
| A guard that dominance had pushed out comes back when nothing implies it any more | leaving it out | otherwise the search would go on without one of the guards |

## 2. The cases of the brief

All of this is checked by the kernel.

| Case | What happens | Test |
| --- | --- | --- |
| the same guard twice | it is divided once | `copies` |
| the divided fact goes | the attempt stands | `premise_gone` |
| **the row that came out goes** | the attempt falls. **With the old table `a ≤ b` never comes back** | `result_gone`, `stale` |
| another fact says as much | `named` drops the attempt, `exact` keeps it | `rules_differ` |
| **the place of a guard is used again** | "place 0 was divided by 2" was said of `2a ≤ 2b + 1`. For `2b + 1 ≤ 2a`, which is there now, the division gives a new fact | `place_reused` |
| dominance, eviction | the first hurts nothing, the second takes five attempts | `dominance`, `eviction` |
| a guard goes that two lines out of five don't use | these two are kept, with new numbers | `replayed` |
| on the original term | a request with a result is edited, the search goes on with its table, and the edited term has none | `client` |

## 3. How many attempts stay

Six sets of requests, five of them from earlier steps and one drawn for this one. Each goes through step M51's rounds, with room for 60 active facts and for 15. If anything was divided, there are five edits: one guard goes, its constant is one smaller or larger, one of its coefficients is one larger, or one derived fact goes.

| | 60 facts | 15 facts |
| --- | ---: | ---: |
| cases | 4,020 | 4,010 |
| attempts before the edit | 97,370 | 76,045 |
| kept by `exact` | 75,258 (77%) | 60,461 (80%) |
| kept by `named` | 62,897 (65%) | 49,217 (65%) |
| divisions looked at afterwards, `clear` | 25,993 | 232,065 |
| the same, `exact` | 13,145 (51%) | 202,040 (87%) |

- **A guard costs more attempts than a derived fact.** With 60 facts `exact` keeps 72% when a guard goes, and 96% when a derived fact does.
- **With 15 facts most of what is kept is lost again on the way**, because facts are evicted all the time.
- **The archive:** with 60 facts 112,021 of 174,885 lines are kept (55% when a guard changes or goes, all when a fact does), and every one of them was worked out again and accepted.
- **The reply is often another one**, as it should be: in 1,582 cases of the 4,020 the edit changes it.

| Rule fixed before the first run | Outcome |
| --- | --- |
| Keeping attempts is worth it if 25% fewer divisions are looked at | **60 facts: yes in all six sets** (37 to 56%). **15 facts: only in two** (`near` 25.0%, `small` 36%), the others 3 to 20% |
| `named` before `exact` if it keeps 95% as many | **no**, 73 to 88% |
| Recommended if the better of them takes at most 95% of the time of `clear` | **no**, 102 to 117% in every set and with both limits |

## 4. What it costs

Compiled code from the edited state on, median of three, the ways in turn. The time of `clear` is 1.

| Set | `clear`, 60 facts, ms | `m51` | `named` | `exact` | `clear`, 15 facts, ms | `m51` | `named` | `exact` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `near` | 129 | 1.02 | 1.06 | 1.10 | 3,241 | 1.10 | 1.05 | 1.10 |
| `near2` | 490 | 1.06 | 1.02 | 1.04 | 3,470 | 1.11 | 1.05 | 1.11 |
| `coupled` | 97 | 1.05 | 1.10 | 1.20 | 1,051 | 1.14 | 1.10 | 1.23 |
| `small` | 20 | 1.04 | 1.17 | 1.27 | 21 | 1.04 | 1.17 | 1.25 |
| `crowded` | 2,381 | 1.03 | 1.03 | 1.12 | 5,712 | 1.11 | 1.05 | 1.15 |
| `later` | 134 | 1.06 | 1.12 | 1.24 | 1,071 | 1.32 | 1.17 | 1.45 |

- **Most of the time is the simplex method's.** There is little to win with the divisions.
- **Settling the table is paid for in every case**, and many searches end before they divide anything. For a single case `named` takes 1.06 to 1.45 times as long as `clear` in the middle, and up to 12 times at worst. `exact` takes up to 20 times.
- **Objects:** `named` makes as many as `clear` (0.99 to 1.02), `exact` 1.06 to 1.65 times as many, and step M51 1.04 to 1.29 times.
- **What `clear` gains on step M51 isn't the table.** For `later` with 15 facts it left out only 197 divisions of 52,688, and still took a quarter less time. It asks if a row is new before the row gets a line. I haven't timed this change alone.

## 5. What goes wrong without a rule

| Table | 60 facts: other facts at the end | of these, another reply | 15 facts: other facts | another reply |
| --- | ---: | ---: | ---: | ---: |
| the old one, not settled | 157 | 3 | 54 | 3 |
| one that goes by places | 554 | 41 | 215 | 29 |

Most of these replies are another solution, or a longer or shorter derivation. In five searches a solution is lost: the reply is that nothing new is found. No reply is false, since step M23's check still decides.

## 6. What this suggests

- **P1. Don't keep attempts for this finder.** After an edit begin with an empty table, or with none. If divisions ever become expensive, `exact` is the rule to take, since `named` loses too much.
- **P2. If step M51's finder is adopted, look before dividing** (`try_`). It is a small change with a proof (`try_spec`), and it needs no table. It should be timed alone first.
- **P3. Keep the archive after an edit** (`edited`). When a guard changes or goes, 55% of the lines survive with their evidence. Whether going on from there is better than a new search wasn't asked here.

## 7. Checks, trusted inputs, and what is open

**Commands:** `scripts/m119/run.sh DIR` (eight minutes after `lake build`). `PROTOCOL.md` was fixed before the first run and nothing was changed afterwards. `recorded.txt` is that run.

| What | By |
| --- | --- |
| The same reply, facts and archive as step M51's rounds | the theorems, and a comparison in all 8,030 cases |
| The number of attempts that stand | Lean, and a count from the rows without Lean (`retry.py`) |
| The archive after each edit | step M23's check |
| The active facts after each edit | the theorem, and all small numbers that satisfy the edited guards, 164,942 points |

**First unmet obligation:** a bound on what going on after an edit loses or gains against a new search. A derived fact that dominance had pushed out isn't brought back, only guards are.

**Open:** two edits at once (the rules hold for any deletion, `replay` is for one edit); a table that is settled only when a division is due.

**Timing:** one container with 4 cores and nothing else running.

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `import-bounds.py`; `value_readers.py`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b`, `c` and `d`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m119/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M119Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel for the theorems and `M119Tests`. For the measurement also the compiler and `retry.py`.
