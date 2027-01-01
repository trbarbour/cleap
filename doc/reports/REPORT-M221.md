# Report M221: a second search that begins where the first one stood

1 January 2027 · brief: `doc/TASK-LEAN-AFTER-1635.md`, M221 · base: main b89a8f2a · trace: `doc/trace/M221.md` · protocol: `scripts/m221/PROTOCOL.md`

## 1. Result

After a missed division `#logic_neg_find (changing := x)` makes a small second search. Step M210 found no safe rule to leave it out. This step asks what can be justified instead.

- **From what the command keeps today, nothing.** Two questions leave the same record of the first search, and the second search answers only one of them. So a rule on that record that loses no answer leaves out neither (`no_rule`, checked by the kernel).
- **With one state more for each half, the shared part needn't be done twice.** The second search may begin where the first one tried its first division. It then gives the same result in every respect, for any limits and orders (`findFrom_same`, proved).
- **The same state can justify leaving the search out** (`outOfSteps_none`, proved). At the command's limits it never does: 0 of 969 questions.
- **It isn't worth it.** The second search gets 4% faster on recorded questions and not at all on new ones. Both searches together get slower in this study.

**I advise leaving the command as it is.** There is nothing for Tim to decide.

## 2. Why the record isn't enough

`7x + 10y + 16z = t`, first with six divisions, then with five, everything else equal (step M210's `fewer_finds`):

| `t` | First search | What stopped it | Second search |
| --- | --- | --- | --- |
| 116 | no answer | the same | a solution |
| 15 | no answer | the same | no answer |

At the command's own limits `trap0` and `trap1` of step M189 are such a pair (evaluated, not proved).

## 3. What is proved

A **mark** is the state of a half when it tries its first division: the facts, the steps made, and whether a sum was refused (`Mark`). Up to there the order of the divisions can't matter.

- **`arrive_near`**: with other limits a half gets to the same state after the same number of steps, or it runs out of steps.
- **The test** (`test₁`, `test₂`) reads the mark. No sum was refused, there were never more facts than the other search may have, and the second half left no fact out. The bits of the other search must be at least as many, and its archive and rule for replacing facts the same.
- **`findFrom_same`**: the second search from the marks is the second search: reply, evidence, steps, divisions, facts and barriers. A half whose mark doesn't pass starts from the beginning, so the theorem needs no premise but that the marks are the first search's own.
- **`outOfSteps_none`**: if the first half needed more steps than the second search has, and the second half needed any, then the second search has no answer.
- **`look_same`**: the command's two searches done in this way give the command's answer.

Where a guard has a common divisor, the first search gets another guard than the second. Then it starts from the beginning.

## 4. The tests that the brief names

| Test | Outcome (`M221Tests`) |
| --- | --- |
| `fewer_finds` | begins at the mark in its first half, and finds the solution; proved. The second half had too many facts, so it starts anew |
| `refuted` | begins at both marks, and finds the solution |
| all six held-out answers of step M210 | begin at both marks, and find the same six solutions |
| a search that may be left out | 15 with three steps allowed: proved without running it. With four steps the test says no |
| a broken test that lets every mark through | the half ends with five facts where three are allowed |
| a refused sum, or too few places for facts | the mark isn't used |

## 5. The count

1,008 recorded questions that reached the second search, and 1,400 new ones, of which 198 did:

| Questions | Second search | With an answer | Common divisor | Begin at the first mark | At both | May be left out |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Recorded | 1,008 | 151 | 198 | 806 | 714 | 0 |
| New | 198 | 4 | 39 | 159 | 159 | 0 |

- **Another result: 0** of 969 compared. Each solution was checked on its guards without Lean, and each recorded question has the answer that step M210 recorded.
- **Never left out**: a first half makes 42 steps at most before its first divisions, and the second search has 500.
- **Shared steps**: in the middle 15% of the second search's.

## 6. Times

48 questions, four rounds, one process alone. All questions together, in milliseconds:

| | Recorded, 24 | New, 24 |
| --- | ---: | ---: |
| the second search | 3,078 | 4,177 |
| the second search from the marks | 2,950 | 4,196 |
| the command's first search | 5,956 | 8,139 |
| the first search that keeps marks | 8,486 | 12,925 |
| the command's two searches | 9,223 | 11,655 |
| the same with marks | 11,455 | 15,638 |

- **The shared steps are the cheap ones.** They are made on the few guards. The later rounds work on 40 facts.
- **The first search is slower here mostly for another reason**: the command's own (step M113) checks fewer numbers, and the one with marks is step M92's. How much of the difference is the marks wasn't measured apart. **If keeping them cost nothing**, the gain would be the 128 ms of the first two rows: 1.4% of both searches on recorded questions, none on new ones. The rule fixed beforehand was 5%.
- 23 of the 48 took more than 100 ms longer with marks. `scripts/m221/summary.txt` names each.

## 7. What isn't shown

- **First unmet obligation**: the same for the work after the first division. There the two searches have different facts as soon as 40 are reached, a division is left out, or the order moves a guard. Most of the time is spent after that.
- At the command's limits the answers in section 4 are evaluated. The theorems hold for all limits.
- The new questions are of step M210's families, not of users' queries.

## 8. To repeat it

`lake build Cleap.Tests.M221Tests` checks the proofs and examples. For the count: `lake build` in `scripts/m221`, then `python3 scripts/m221/run.py ask DIR` (13 minutes with two processes) and `time DIR` (8 minutes). `python3 scripts/m221/run.py tables scripts/m221/runs.jsonl scripts/m221/times.jsonl` prints `summary.txt` again without Lean.
