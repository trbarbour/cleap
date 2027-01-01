# Report: step CA37K (remember useful upper-bound plans)

31 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA37.md` (PR 1637), CA37K · Builds on [CA36K](REPORT-CA36K.md) and [CA32D](REPORT-CA32D.md) · Trace [`doc/trace/CA37K.md`](../trace/CA37K.md) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` · Sources [`agda/clients/CA37K/`](../../agda/clients/CA37K), [`agda/test/refused/CA37K/`](../../agda/test/refused/CA37K), [`agda/ca37k/`](../../agda/ca37k)

## 1. Answer

**With a memory of the choices, more answers no longer make the upper limit worse, as long as no pair changes.** Each look notes which earlier blocks it took together for each block. The next look works these out with the new answers beside its own choice, and uses the better one. That is proved.

**It can also beat the best number of all looks.** In the smallest case I found, six blocks with all pairs known, the client reads 30 before and after two triples. With what was noted before them the last look gives 29, which is the number.

**In practice it gains little.** For small families nothing changes. For held-out families of 9 and 12 blocks up to 17% end narrower, mostly by one row. No family ends wider.

**It doesn't mend CA36K's example.** With the queue's triple first, no look ever makes the good choice, and a choice that nobody made can't be recalled.

**A new pair can still make a memory worse,** since it can change the plan. So the best number must be kept beside it.

## 2. How it works

| Module | Content |
| --- | --- |
| `Recall` | The notes, a look with them, and the best number beside it |
| `Client` | CA36K's client and queue, with such a look after each move that can pay |
| `Safe` | The limits are safe with any notes |
| `Wider` | When the limits don't get wider |
| `Right` | The theorems for whole histories |
| `Controls`, `Histories` | Closed cases |
| `Program` | What the compiled comparison does. Not in the verified core |

**A note** belongs to one block. It names each earlier block that shares something with it, with a mark if that one was taken. If the new choice is worth no more than the noted one, the noted one stays.

**After a new pair** the names are looked for among the earlier blocks of the new plan. Those that aren't there are left out.

**CA36K's client is unchanged.** It asks and pays as before. If the limits meet by the memory, later solves are left over.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **The number is between the limits,** whatever the notes say | `SAFE`, `BETWEEN`, `UNION-BETWEEN` |
| **Same pairs, and at least the same answers for triples: the next look isn't wider.** Here the memory alone counts, without the best number | `SAME-PAIRS` |
| **For a history that changes no pair,** a look after each move ends with limits that are as good as the best number of all these looks | `ALL-LOOKS`, `MEMORY-ENOUGH` |
| A look with any notes is never wider than the client's limits for the same ledger, also after a new pair | `AS-GOOD` |
| With the best number beside it, no move makes the limits wider, whatever changes | `NARROWS`, `NEVER-WIDER` |
| Nothing is paid twice | `SOME-MOVES`, `NO-REPEAT-HERE` |

These hold for every number of blocks and every choice function, not only for `if-gaining`. `SAME-PAIRS` is what CA36K proves for a choice that doesn't depend on triples. A noted choice doesn't.

**A new pair is the exception.** It changes what the blocks share, and it can change the order of the plan. Then neither the client's limits nor those with a memory have to stay as good. `new-pair` is a closed case.

## 4. Controls

| Case | Upper limit | Name |
| --- | --- | --- |
| **CA36K's five blocks,** two triples known | 15 | `client-alone` |
| One more answer, the client | 16 | `client-alone` |
| One more answer, with the note from before | **15** | `remembered` |
| The same without a look before it | 16 | `never-seen` |
| The whole history with the queue's triple first, and a look after each payment | 16 | `Histories.never-seen` |
| Three triples from the queue with a look after two, and with one look at the end | 15 and 16 | `a-look-between`, `one-look` |
| **Six blocks, all pairs, two triples.** The number is 29. The client before, between and after them | 30, 30, 30 | `by-number` |
| The same with the note from before the triples | 30, **29** | `by-memory` |
| **Four blocks, a sixth pair after five.** The memory alone | 6, then **7** | `new-pair` |
| The same with the best number | 6 | `number-beside` |

| Wrong account | Refused file |
| --- | --- |
| A choice is recalled that nobody noted | `NeverLooked` |
| The best number is as good as the memory | `NumberEnough` |
| A memory alone never gets wider, also after a new pair | `AnyPair` |

Each refused file has a neighbour in it that is accepted. I also planted nineteen faults in copies of `Recall` and `Client`. Twelve were refused at first. The other seven were about blocks in another order, notes that `looked` hands on, a stop before the client knows it, and what only the client knows. Closed cases for these were added, and now all nineteen are refused. The six blocks and the four blocks were found by chance search, so smaller cases may exist.

`Histories.agda` is a module of its own that no other one imports.

## 5. Compiled

[`agda/ca37k/run.py`](../../agda/ca37k/run.py) compares three ways for the same moves. **Alone** is CA36K's client. **Number** has a look after each move too, and keeps only the best number. **Memory** keeps the notes as well. CA36K's model of a ledger is used, with a memory of its own in Python.

**The model agrees at each look** of 1,760 families with six kinds of moves each: limits, notes, left-over solves, and that the client is CA36K's until the limits meet.

**Held-out families** are made by chance for this step. The client looks after each of its solves. "Narrower" counts families in which the memory ends narrower than the number. The rows are for all these families together.

| Families | Moves | Narrower | By rows, in all | The limits meet: number, memory |
| --- | --- | ---: | ---: | --- |
| 1,000 of up to 6 blocks, CA36K's kind | All six kinds | 0 | 0 | 956, 956 |
| 500 of 5 to 9 blocks | The client, one at a time | 1 | 1 | 259, 259 |
| | Pairs, then the queue in groups of 4 | 3 | 3 | 259, 259 |
| | Pairs, then the queue in one group | 1 | 1 | 259, 259 |
| 200 of 9 blocks, 5 bits | The client, one at a time | 7 | 8 | 22, 23 |
| | Pairs, then the queue one at a time | 7 | 8 | 21, 22 |
| | Pairs, then the queue in groups of 4 | **10** | 11 | 21, **23** |
| | Pairs, then the queue in one group | 1 | 1 | 21, 21 |
| 60 of 12 blocks, 6 bits | The client, one at a time | 7 | 13 | 1, 1 |
| | Pairs, then the queue one at a time | **10** | 18 | 1, 1 |
| | Pairs, then the queue in groups of 4 | 9 | 14 | 1, 1 |
| | Pairs, then the queue in one group | 1 | 2 | 1, 1 |

- **Never wider** in any of the 10,560 histories, and the extra looks alone gain nothing here.
- **One look at the end has little to remember.** Looks between payments are what fills the memory.
- **It hardly saves a solve.** In all these histories together only ten fewer are paid, in one row of the record.
- The client pays the pairs in its own order. So new pairs come only from its first round.

**Look by look, the best number left aside:**

| Since the look before | Looks | The client's ledger alone gets wider | The memory alone gets wider |
| --- | ---: | ---: | ---: |
| No new pair | 113,199 | 5,964 | **0** |
| A new pair | 37,716 | 19 | 19 |

**Cost.** Up to 1,000 triples in the queue after the pairs. All three ways end with the same limits here.

| Request | Moves | Cells read: alone, number, memory | ms: alone | number | memory |
| --- | --- | --- | ---: | ---: | ---: |
| 14 + 13 + 13 planes | Groups of 4 | 2.2, 7.4 and 7.8 million | 1,458 | 4,809 | 4,627 |
| | One group | 1.4, 2.8 and 2.8 million | 1,061 | 2,042 | 2,079 |
| 40 lines in five directions | Groups of 4 | 1.6, 5.1 and 5.0 million | 960 | 3,351 | 2,849 |
| | One group | 0.8, 1.6 and 1.6 million | 503 | 1,000 | 990 |
| 24 blocks by chance | Groups of 4 | 1.3, 2.8 and 2.7 million | 747 | 1,623 | 1,521 |
| | Groups of 100 | 0.5, 0.9 and 0.9 million | 303 | 576 | 564 |
| | One group | 0.4, 0.9 and 0.9 million | 291 | 532 | 536 |
| 10 blocks with one bit each | Groups of 4 | 28, 51 and 50 thousand | 14.1 | 20.2 | 20.3 |
| | One group | 11, 16 and 16 thousand | 9.1 | 11.1 | 11.0 |

- **The looks cost, and not the notes.** The client reads its limits, and then the look beside it reads them again. So a run takes about twice as long, and about three times for 40 blocks with groups of 4. Against a look without notes the memory reads at most 6% more cells.
- **"Number" is a little slow here,** because it makes an empty memory after each move, and that works out the plan once more. So its times aren't a fair price for a number alone.
- **Live data is the same within 0.05 MB,** between 0.2 and 2.0 MB, except that for 40 blocks and one group the memory needs 0.06 MB more than the client, and the number 0.11. At 40 blocks a note has at most 780 names in all. It is the most that a collection saw in a separate run with a complete collection after each 64 kB, so also near the end.
- Median of seven interleaved rounds after a warm-up, the whole process for one request. Starting and stopping takes 0.7 ms. No run was stopped at 60 s or 2 GB. All ranges are in [`times.txt`](../../agda/ca37k/times.txt), raw samples in [`raw.csv`](../../agda/ca37k/raw.csv), counts in [`recorded.txt`](../../agda/ca37k/recorded.txt).

## 6. Limits

- Only the last choice that was used is kept for each block. An older one that would become better with later answers is lost.
- The client's questions still come from its own greedy choice. It doesn't ask for the triples that a noted choice lacks.
- `MEMORY-ENOUGH` compares looks at the same moments. The client also looks within a move, and the best of these is kept as a number.
- The held-out families are of one kind each, with one to three conditions for a block. Other kinds can gain more or less.

## 7. Recommendation

**No change to a landed client is proposed.** The gain is small, and beside the client it doubles the time. If a later client reads its limits only once, a memory costs little there and removes CA36K's surprise for fixed pairs. Then the best number has to stay beside it.

## 8. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=d9903a84b871aaf2d4d1d959928b16f54725d6b1 agda/scripts/check.sh` | Part `clients` passed, and this step's refused files by the script's own function. The inventory gate passed. The whole part `roots` and the study groups were left to CI |
| `agda/caf2/run.sh roots` with the seven modules named in `agda/ca37k/roots.txt` | Passed. They reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca37k/run.py record'`, and `measure 7` | As in section 5. By hand, not in CI |
| `python3 -m mypy --strict agda/ca37k/run.py` | Passed |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the counts. **Measured:** times and live data. **Trusted for section 5 only:** the parts of the program that read and print, Agda's compiler, GHC and the Python model.
