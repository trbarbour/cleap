# Report M209: repeated questions about a change

A private study (`doc/TASK-LEAN-AFTER-1570.md`, PR 1635). No command, limit or default changes. Rules: `scripts/m209/PROTOCOL.md`, committed before the run.

## Result

`#logic_neg_find (changing := x)` goes over the alternatives of a choice a second time when a later one has brought a number. It may then ask one of them what it was asked before. **`M209Memo` looks such a question up, and each answer it gives is proved to be the search's. The command has little use for it.** With the command's own limits 32 of 11,804 questions are repeats, in 17 of 2,089 lines, and only three of the 32 had stopped at a limit. One line of the 2,089 gains clearly: `drawn3 (8, 4)` takes 1.3 s in place of 2.1 s. The other 239 of the 242 repeated stops of step M198 are at the study's small limits.

**Recommendation: leave the command as it is.** The memo is for a search with much smaller limits, or with many alternatives that stop.

## 1. The repeats

`python3 scripts/m209/measure.py baseline` lists the 242 repeated stops of step M198's record, by line, alternative and range. Every repeat there had the answer of its first time.

| Limits | Stopped again | Nothing there, again |
| --- | ---: | ---: |
| The command's | 3 | 29 |
| 4 divisions (`steps4`) | 90 | 29 |
| Small numbers (`bits4`) | 83 | 0 |
| 1 round (`rounds1`) | 66 | 25 |

The three are `need` in `drawn0 (8, 4)`, `drawn0 (13, 2)` and `drawn3 (8, 4)`, all with "less". Since step M199A the search simplifies its rows first. At the small limits 227 repeats are left of 293, and at the command's the same 32.

## 2. The key

| Part | Where | Pairs of questions that differ in this part alone | With another answer |
| --- | --- | ---: | ---: |
| Alternative | type: the rows of `q` | 23,801 | 4,691 |
| Requested value | type: a guard among the rows | 580 | 131 |
| Today's number | type: `q.today` | 94,447 | 25,954 |
| Direction | type: `q.side` | 10,333 | 2,048 |
| Limits | type: `lim` | 34,476 | 14,358 |
| Interval | the key within `Memo q lim` | 30,408 | 13,900 |

The last column (`measure.py keys`, from step M198's record) counts the wrong answers that a memo could give without that part in its key. So **no part can be left out**.

- **A memo for another question doesn't compile**: `Memo q lim` has the question and the limits in its type. `Tests` has the four refusals.
- **An entry carries a proof** that it is what the search answers (`Memo.valid`). An interrupt, one of Lean's own limits, or a stop at a smaller allowance is not such an answer, so there is no way to put it in. The search is a pure function of question, limits and range. A stop at exactly these limits may be looked up, since asking again would stop again.
- **Within one request**: `seek` starts every direction with empty memos.

## 3. The same answers

| Claim | Evidence |
| --- | --- |
| A looked-up answer is the search's | `Memo.ask_same`, `Tests.only_true` |
| One alternative: the same questions, exclusion, number and end | `one_same` |
| All alternatives | 1,124 requests, both directions, step M198's settings: **no report differs** (`summary.txt`) |

**First obligation that isn't proved:** that `seek` over all alternatives equals `M198Seek.seek`. Both are programs in `MetaM`, so this was compared and not proved.

At most `propext` and `Quot.sound` are used.

## 4. Cost

- **Searches saved**: 32 of 11,804 with the command's limits, 227 of 22,300 with the small ones.
- **Memory**: a memo keeps one entry for each search, at most 29 for one direction of a request. Allocations are the same or fewer in every line. Memory at the peak wasn't measured.
- **Time**: three rounds in turn, medians, the search for both directions.

| Lines | Number | Before | With a memo | Allocations |
| --- | ---: | ---: | ---: | ---: |
| With a repeat | 17 | 56.9 s | 56.2 s | 324.1 to 319.9 million |
| Without, as a control | 51 | 4.18 s | 4.20 s | 26.0 to 26.0 million |

The 29 repeats that found nothing were quick the first time, so looking them up saves almost nothing. Single rounds differ by up to 4 s for the same work, so four lines were asked eight times more:

| Line (`need`) | Before | With a memo | Slower in |
| --- | ---: | ---: | --- |
| `drawn2 (8, 4)` | 3,467 | 3,453 | 4 of 8 rounds |
| `drawn3 (8, 4)` | 2,099 | 1,268 | 0 of 8 |
| `long_held15 (8, 4)` | 6,310 | 6,060 | 2 of 8 |
| `long_held15 (13, 2)` | 6,194 | 6,171 | 5 of 8 |

In the three rounds both `long_held15` lines had a median loss above 100 ms, 339 and 353. **The eight rounds don't show it again**, and the allocations are the same, so it was noise. `drawn3` is the one line with a real gain: its repeat is a question that had stopped at a limit.

## 5. For later

- The second pass also starts its exclusions afresh, and asks again what the first pass has excluded. Taking the first pass's exclusions along would save the 29 other repeats without a memo. They cost next to nothing, so this isn't worth a step.

## 6. Acceptance

| Asked | Where |
| --- | --- |
| The 242 repeats identified | section 1, `measure.py baseline` |
| Key with all parts | `Memo`, section 2 |
| No reuse of interrupts, exhausted budgets or smaller stops | `Memo.valid`, `Held.ask` |
| Equivalence for repeats | `Memo.ask_same`, `one_same` |
| Every part of the key mutated | `Tests`, "A key with a part left out"; `measure.py keys` |
| Searches, memory, time | section 4 |
| An example that imports it, with repeats | `Tests`, `twoStops`: 18 questions, 13 searches |
| Controls | `farFirst` and `unread`: nothing repeated |

Records: `scripts/m209/data`, read by `measure.py tables`.
