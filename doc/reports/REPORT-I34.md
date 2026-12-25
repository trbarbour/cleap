# Report: step I34 (what does each waiting pull request cost the one being merged?)

25 December 2026 · Claude for Timothy Barbour · Brief: "I34" in `doc/TASK-LEAN-AFTER-526.md` · Tools, data and tests `scripts/i34/` · Trace `doc/trace/I34.md` · Base: main `996a0f86`, repeated on `79a39802`, which holds PRs 530 and 541

Offline only. The live queue, CI and the integration rules are unchanged, and the integrator's program was not touched. GitHub was only read.

## 1. Answer

**On 24 December each ready change that waited added about 3 seconds to every landing, and about 10 more if it conflicted with `main` in the generated lists. PRs 530 and 558 have taken nearly all of that away.** 530 is in `main`. 558 is still open, but the queue has run with it since 00:22 UTC on 25 December.

| Each further waiting change costs every landing | Before (measured) | Before (simulated) | With PR 530 (simulated) | With PRs 530 and 558 (simulated) |
| --- | ---: | ---: | ---: | ---: |
| ready | **3.2 s** (95%: 2.9 to 3.5) | 3.0 s (set to agree) | 0.0 s | 0.0 s |
| in addition, if its lists are tested | **10.4 s** (8.9 to 12.2) | 9 s (one build of the inventory, timed apart) | 9 s | 0.1 s |
| not ready | not told apart | 0.4 s | 0.4 s | 0.4 s |

- **The queue now chooses in 19 seconds at the median, not 88**, with 15 to 24 changes open. That is measured, on the eight undisturbed landings since 558. Each open change still adds 0.8 s (0.1 to 1.4; ten choices, so take only the size of it).
- **Ten more waiting changes would have cost 58 seconds for each landing** (52 to 65) before, if one in four is in the lists: 5.4 landings in a busy hour instead of 5.9. Now they would cost about 8 by the measured slope, and 0 to 4 in the simulation.
- **So the integrator's own time is no longer a reason to keep the queue short.** The checks of the front change, 454 seconds at the median, are nearly 80% of a landing with both PRs.

**Recommended: land PR 558**, which does what the first version of this report proposed. I recommend no further change to the choice. The next seconds are in the checks.

The choice itself is right at every length: 54 of 54 choices in the grid, with each of the two versions of the program, and 168 of 168 in the tests equal those of a rule that looks at every change.

## 2. What is measured and what is simulated

| | Source | What it can say |
| --- | --- | --- |
| **Measured** | the integrator's own log from 24 December, 15:07, to 25 December, 02:03 UTC (82 choices, `cycles.json`) and GitHub's times for 211 pull requests (`landings.json`) | seconds, for the queue as it was. No time for a single change, no counts of calls or bytes |
| **Simulated** | the integrator's program, unchanged, on made-up queues, with a stand-in for GitHub, real Git on local repositories, and a clock that moves by a set amount for each call (`hub.py`, `replay.py`) | exact counts, at any length and in any state. The seconds follow from the amounts set |

The counts don't depend on the amounts set (`test_counts`).

## 3. Measured

From a landing to the next choice, by least squares over the choices that came right after a landing. The ranges are 95%, from 2,000 resamplings.

| Fitted to | Choices | Fixed, s | Each ready change confirmed, s | Each change whose lists are tested, s | Left over, s |
| --- | ---: | ---: | ---: | ---: | ---: |
| **After 17:12 UTC, every version of the queue** | 47 | 5.5 (0.2 to 10.9) | 3.2 (2.9 to 3.5) | 10.4 (8.9 to 12.2) | 13 |
| After 17:12, with neither PR | 21 | 13.1 (−27.7 to 46.8) | 2.9 (1.4 to 4.6) | 11.3 (6.7 to 16.5) | 10 |
| The whole day | 56 | 16.1 (8.5 to 25.6) | 3.1 (2.7 to 3.4) | 8.5 (6.2 to 10.7) | 18 |

I use the first row. In it a choice with PR 530 counts one confirmation, and one with PR 558 at most one test of the lists. Until 17:09 the queue also logged pairs, which held some choices up, and I can't separate that.

| Open changes | Choices | The queue ran with | Seconds from landing to choice: median, range |
| --- | ---: | --- | ---: |
| 13 to 24 | 6 | neither | 89, 73 to 97 |
| 13 to 24 | 2 | PR 530 | 52, 50 to 53 |
| 13 to 24 | 10 | PRs 530 and 558 | 18, 11 to 25 |
| 25 to 32 | 9 | neither | 82, 68 to 109 |
| 25 to 32 | 9 | PR 530 | 50, 31 to 114 |
| 33 to 45 | 6 | neither | 158, 114 to 201 |
| 33 to 45 | 5 | PR 530 | 55, 49 to 58 |

Where the time of one landing goes: 33 landings that came right after another one and that nothing else disturbed.

| Until | Median, s | Range |
| --- | ---: | ---: |
| the choice | 58 | 11 to 141 |
| its checks begin (selection written down, branch refreshed, runners start) | 40 | 34 to 57 |
| they are green | 454 | 393 to 560 |
| it has landed | 48 | 23 to 77 |
| **in all** | **614** | 498 to 730 |

| The queue ran with | Such landings | Until the choice: median, range | In all: median, range |
| --- | ---: | ---: | ---: |
| neither | 14 | 88, 50 to 141 | 613, 555 to 701 |
| PR 530 | 11 | 53, 31 to 114 | 668, 546 to 730 |
| PRs 530 and 558 | 8 | 19, 11 to 25 | 584, 498 to 666 |

(The medians of the parts don't add up to the median of the whole.) The last column says little about the PRs, because the checks vary by more than the choice takes: the landings with PR 530 alone had slower ones.

Only the first part grows with the queue. The last one doesn't: −0.30 s for each open change (−0.89 to 0.40).

**By where the checks start from.** An Agda-only landing publishes no store of compiled Lean modules, so the Lean suite after it began from an old one. PR 541 makes it take the store of the last Lean landing. This doesn't touch the choice.

| The checks of a landing | Landings | Seconds from the first to the last: median, range |
| --- | ---: | ---: |
| Agda only | 25 | 434, 366 to 500 |
| Lean, after a landing that ran the Lean suite | 13 | 468, 378 to 553 |
| Lean, after one that ran Agda only, before PR 541 | 12 | 532, 438 to 994 |
| The same, with PR 541 | 1 | 418 |

**One landing (PR 545) can't show what PR 541 saves.** It is only as expected: no slower than a Lean landing after another one.

**One test of the lists** took 8.6 to 9.3 s on my machine, and 71 s the first time, with nothing built. The integrator's trial of PR 530 (27 open, 19:46 UTC) gave 80 s for a first look and 11 for the next, and in an earlier run 69 and 4.

## 4. Simulated: one choice, before PRs 530 and 558

The same change is chosen at every length. Just after another landing, seconds by the model's clock:

| Situation | q = 1 | 4 | 8 | 16 | 32 | 64 | For each further one | Of it: API calls, fetches, inventory builds | KB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| All ready | 5 | 14 | 26 | 50 | 99 | 195 | **3.0 s** | 5.0, 1.0, 0 | 107 |
| All ready, the queue just started again (cold) | 7 | 23 | 44 | 86 | 170 | 339 | **5.3 s** | 8.0, 2.0, 0 | 155 |
| Every second one ready | 5 | 9 | 15 | 29 | 56 | 111 | **1.7 s** | 3.0, 0.5, 0 | 82 |
| None of the others ready | 5 | 6 | 8 | 11 | 17 | 29 | **0.4 s** | 1.0, 0, 0 | 57 |
| One in four has a new head since the last look | 5 | 14 | 32 | 67 | 138 | 280 | **4.4 s** | 7.2, 1.5, 0 | 150 |
| One in four conflicts in the generated lists | 5 | 23 | 44 | 86 | 171 | 340 | **5.3 s** | 5.0, 1.0, 0.25 | 107 |
| One in four is older and blocked by another conflict | 5 | 14 | 26 | 50 | 99 | 196 | **3.0 s** | 5.0, 1.0, 0 | 107 |
| One in four is older, and its review has a finding since | 5 | 14 | 26 | 50 | 98 | 195 | **3.0 s** | 5.0, 1.0, 0 | 107 |
| One in four is older and was overtaken before: a halt | 5 | 14 | 26 | 50 | 99 | 195 | **3.0 s** | 5.0, 1.0, 0 | 107 |

By part of the program, at q = 64, in seconds:

| | Discovery (the list, `main`, all heads) | Record reads | Confirmation | Conflict checks |
| --- | ---: | ---: | ---: | ---: |
| All ready | 1.9 | 0 | 192 | 1.6 |
| Cold | 1.9 | 143 | 192 | 1.6 |
| One in four in the lists | 1.9 | 0 | 192 | 146 |

- **Confirmation is nearly all of it**, because the program asks everything about every ready change again before it chooses. Blocked and refused changes cost as much as ready ones, since it learns that they are out only after asking.
- **An ordinary conflict costs nothing extra** (0.025 s). Only a conflict in Lean files alone starts a build.
- **Discovery hardly grows** in calls. In bytes it does: the list of open changes is about 18 KB for each.
- **Below four changes** the "one in four" rows have none of that kind.

The amounts set for one call: 0.38 s for a question to GitHub and 1.1 s for a fetch, so that a confirmation takes the 3.0 s measured; 9 s for a build of the inventory, timed; 0.02 s for a trial merge and 0.005 s for another Git command. Only the split between question and fetch is a guess. It moves the cold row, which the trial confirms (2.3 s simulated; 65/27 and 69/27 measured), and the rows with new heads.

### The same, on the `main` that holds PR 530

Seconds by the same clock, program of `79a39802`. All 54 choices are the expected ones. The last two columns are for the head of PR 558 (`1798deec`, not landed; lengths 1, 16 and 64; 27 of 27 choices).

| Situation | q = 1 | 4 | 8 | 16 | 32 | 64 | For each further one | With PR 558: q = 64 | For each further one |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| All ready | 5 | 5 | 5 | 5 | 6 | 6 | **0.0 s** | 6 | **0.0 s** |
| All ready, cold | 7 | 14 | 23 | 41 | 77 | 150 | **2.3 s** | 150 | **2.3 s** |
| Every second one ready | 5 | 6 | 6 | 8 | 11 | 18 | **0.2 s** | 18 | **0.2 s** |
| None of the others ready | 5 | 6 | 8 | 11 | 17 | 29 | **0.4 s** | 29 | **0.4 s** |
| One in four has a new head since the last look | 5 | 5 | 11 | 22 | 45 | 91 | **1.4 s** | 91 | **1.4 s** |
| One in four conflicts in the generated lists | 5 | 14 | 23 | 41 | 78 | 151 | **2.3 s** | 16 | **0.1 s** |
| One in four is older and blocked by another conflict | 5 | 5 | 5 | 5 | 6 | 7 | **0.0 s** | 7 | **0.0 s** |
| One in four is older, and its review has a finding since | 5 | 5 | 8 | 14 | 27 | 51 | **0.8 s** | 51 | **0.7 s** |
| One in four is older and was overtaken before: a halt | 5 | 5 | 26 | 50 | 99 | 195 | **3.1 s** | 195 | **3.0 s** |

- **What still grows** is what the choice really rests on: heads that are new since the last look, and older changes that must be shown to be out.
- **A halt still asks everything about every change.** It stops the queue for the integrator anyway, so its 50 seconds at 16 changes don't matter.
- The real choice takes longer than this, 19 seconds against 5 to 14. The model leaves out the store and red-`main` checks.

## 5. Simulated: one whole landing, before PRs 530 and 558

From the landing before to its own, with the program's own waiting: it looks every 30 s, and looks at the queue once while the checks run. The checks take 435 s (mean of three runs, at 425, 435 and 445 s).

| Situation | q | Choosing | Refresh | Checks | Noticing and merging | Total | Work hidden behind the checks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| All ready | 1 | 5 | 12 | 435 | 37 | 490 | 22 |
| | 16 | 50 | 12 | 435 | 42 | 539 | 26 |
| | 32 | 99 | 12 | 435 | 46 | 592 | 30 |
| | 64 | 195 | 12 | 435 | 41 | 684 | 37 |
| One in four in the lists | 16 | 86 | 12 | 435 | 42 | 575 | 26 |
| | 32 | 171 | 12 | 435 | 46 | 664 | 30 |
| | 64 | 340 | 12 | 435 | 41 | 828 | 37 |

**The critical path grows by what the choice takes, and by nothing else.** The look during the checks brings the records up to date, which is why a warm choice reads none. It doesn't help with confirmation or lists: the first is repeated on purpose, and the second depends on the `main` that has just moved. The few seconds of change in "noticing" come from where the end of the checks falls between two looks.

The real landing takes longer than this one at the same length. It holds things that the model leaves out: the time for runners to start, and the store and red-`main` checks, which don't depend on the queue.

**On the `main` that holds PR 530** (`79a39802`) the same landings, seconds:

| Situation | q | Choosing | Total | Before |
| --- | ---: | ---: | ---: | ---: |
| All ready | 1 | 5 | 490 | 490 |
| | 16 | 5 | 494 | 539 |
| | 32 | 6 | 499 | 592 |
| | 64 | 6 | 495 | 684 |
| One in four in the lists | 16 | 41 | 530 | 575 |
| | 32 | 78 | 571 | 664 |
| | 64 | 151 | 639 | 828 |

The other parts are the same to the second.

## 6. What it means

**Ten more waiting changes, all ready**, on the measured landing of 614 s:

| | More for each landing | Landings in a busy hour |
| --- | ---: | ---: |
| As measured | | 5.9 |
| Before, none in the lists | 32 s (29 to 35) | 5.6 |
| Before, one in four in the lists | 58 s (52 to 65) | 5.4 |
| With PR 530, one in four in the lists | 26 s (22 to 30) | 5.6 |
| With PRs 530 and 558, by the measured 0.8 s for each open change | 8 s (1 to 14) | 5.8 |

In a round of 40 landings, 58 seconds each were 39 minutes for the last one. Other costs of a long queue, such as conflicts between waiting changes, aren't part of this step.

**What PR 558 does.** `generated_conflict(main, head)` kept its answers by `main` and head together. So after each landing it checked out `main` and ran `lake exe inventory --list-generated` for every waiting change with a conflict in Lean files, although that list depends on `main` alone. PR 558 keeps the list by `main`. The answers stay the same, because the list is read from the same commit. One build is left for each landing. It could move behind the checks only with a guess about the next `main`, which isn't worth it.

## 7. Limits

- **Eleven hours, one integrator, 47 choices.** The number of ready changes and the number in the lists rose together over the day, so their two costs are partly confounded. They separate mainly because PR 530 switched one of them off, and PR 558 the other. The independent timings (9 s for one test; 63.7 to 65 s for confirming 27 open changes) agree with the fit.
- **The versions of the queue ran one after another**, each at its own length of the queue: 558 only with 15 to 25 open changes. That it stays quick at 40 is simulated, not measured.
- **How many changes had their lists tested** isn't in the log. I worked it out from each head and `main` at that moment, and left out changes that the integrator had marked as blocked. An unmarked error there would move the second cost.
- **The simulation takes GitHub's answers to be equally fast** at every size and hour, and has no rate limit. Before PR 530, 64 ready changes meant about 320 questions for each choice, against GitHub's hourly allowance of 5,000 for a token, so at six landings in an hour about 1,900. That is a calculation, not an observation.
- **Bytes** are counted from sizes of real answers sampled on 24 December. They are estimates of what is read, not of traffic on the wire.
- **PR 541 has one landing so far.** A few more Lean landings after Agda ones would show what it saves; `measure.py` sorts them by itself once the data are taken again.

## 8. To repeat

| Command | What it does | Time |
| --- | --- | ---: |
| `scripts/i34/measure.py` | section 3, and the table of section 6 | 1 s |
| `scripts/i34/replay.py --scripts DIR selection` | section 4. Exit 1 if a choice differs. DIR: `scripts` of a checkout of `996a0f86`, `79a39802` or `1798deec`; without it, the program beside it | 2.5 to 5 min |
| `scripts/i34/replay.py --scripts DIR --sizes 1,16,32,64 cycle` | section 5 | 5 min |
| `scripts/i34/test_i34.py` | 10 tests | 1.5 to 3 min |
| `MYPYPATH=scripts:scripts/i34 python3 -m mypy --strict scripts/i34/*.py` | no errors | |

These need Git and Python 3.13, no network and no Lean. `snapshot.py SINCE` made `landings.json` (it reads GitHub), and `extract.py LOG` made `cycles.json` from the integrator's log. The second needs every pull request's head: `git fetch origin '+refs/pull/N/head:refs/i34/N'` for each N in `landings.json`. The log itself is in the project's files, not in the repository.
