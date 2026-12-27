# Report on step M150: sums that leave the zeros out

Brief: `doc/TASK-LEAN-AFTER-1147.md`, M150 (PR 1201). Base: 087b1f369ed54d39dcb70968ec6951830119a4de. Theory: `Cleap/Bridge/M150Sparse.lean`. Tests: `M150Tests.lean`. Trace: `doc/trace/M150.md`. Measurement: `scripts/m150`. **No command, limit or default changes, and no command uses this.**

## 1. Result

**Leaving the zeros out is worth having on the bakery and the exams.** From 45 lines on, reading and checking the evidence together takes 14 to 16% of the time on the bakery and 45% on seven exams, if the evidence is written without its zeros. Step M141's threshold was a tenth faster. The answer, the first wrong line and its reason stay the same,
which is proved.

| From 45 lines on, ratio to today's check | Bakery, 45 to 86 lines | 7 exams, 60 lines | 1,970 short derivations |
| --- | ---: | ---: | ---: |
| Evidence written without zeros (`thin-raw`), reading and checking | **0.14 to 0.16** | **0.45** | 0.86, the check alone |
| Today's evidence, packed by the check (`packed-raw`), reading and checking | 0.66 to 0.79 | 0.86 | 0.90, the check alone |
| Step M141's threshold | 0.90 | 0.90 | 1.02 |

- **Both pass, also on the short derivations**, which I had expected to lose. Most of the gain on long ones is in reading: a plan for 91 days is elaborated in 0.4 s in place of 4.6 s, because a list of 91 numbers with one or two that aren't zero becomes a list of one or two.
- **Dense rows lose.** On 24 lines over 64 unknowns, reading and checking takes up to 2.1 times as long without zeros, and up to 1.3 times with today's evidence. The largest loss is 1.5 s on 1.4 s. No recorded application is like that.
- **Rows without many zeros can come from rows that have them.** The control with 1 number in 16 loses 1.3 times too without zeros, and only breaks even with today's evidence. Every line adds one more guard, so the last lines are nearly full. What counts is the zeros in the lines, not in the request.
- The check needs less memory on the applications: 110 MiB in place of 380 for 91 days.

**Recommendation.** For a checker that reads long evidence, take `packed-raw` first: it needs no other form of evidence, passes both thresholds and loses least on dense rows. The form without zeros gains far more, and it is one that users and `#logic_neg_find` would have to write. That is a change of public evidence, so it is Tim's decision.

## 2. What was built

A row is a list of positions with their coefficients. `addTo m rs ts` adds `m` times one to the other in one pass over both.

- **The sum is right for any two lists** (`coeff_addTo`, `expand_addTo`): with a position twice, out of order, with zeros, and where terms cancel. No condition is needed.
- **On rows in order and without zeros it gives such a row again** (`addTo_pack`). So a line can be compared as it stands.
- **The check says what step M23's check says** (`checkThin_eq`, `checkPacked_eq`), with the same line and reason, for each wrong derivation too.
- **What it accepts has no solution**, however the evidence looks (`checkThin_sound`). An accepted derivation is always a packed one (`accepted_packed`).
- **Earlier lines are found as today**, by walking from the first line. So the comparison is about the arithmetic alone.

The rows of the request stay dense, and the check has to pass over each that it uses. A function by recursion costs the kernel 11 to 16 µs for each number there, and the recursor of lists 6 to 7. `scanFast` uses the recursor. It is equal to `scan`, which can be run as a program (`checkThinFast_eq`), and `Scans` says what the proofs need of either.

| | Evidence | Pass over a dense row |
| --- | --- | --- |
| `list` | today's | none, today's check |
| `packed`, `packed-raw` | today's, each row packed once | by recursion, by the recursor |
| `thin`, `thin-raw` | without zeros | the same, for the rows of the request alone |

## 3. Long derivations

Medians of three on an idle machine, in ms. The plan was fixed before (`scripts/m150/PROTOCOL.md`), after two trial runs that it names.

| Request | Lines | Elaborate, today | without zeros | Kernel, `list` | `packed` | `thin` | `packed-raw` | `thin-raw` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10 days | 6 | 21 | 15 | 25 | 15 | 13 | 14 | 12 |
| 28 days | 20 | 123 | 48 | 155 | 71 | 62 | 61 | 53 |
| 56 days | 45 | 1,142 | 150 | 895 | 427 | 299 | 203 | 176 |
| 84 days | 74 | 3,381 | 260 | 1,731 | 737 | 505 | 496 | 447 |
| 91 days | 86 | 4,629 | 361 | 2,010 | 857 | 704 | 622 | 529 |
| 5 exams | 24 | 212 | 136 | 187 | 150 | 140 | 121 | 132 |
| 7 exams | 60 | 1,356 | 407 | 1,121 | 805 | 760 | 769 | 695 |
| 64 unknowns, 1 in 16 | 24 | 936 | 1,408 | 492 | 582 | 451 | 497 | 415 |
| 64 unknowns, 1 in 4 | 24 | 914 | 1,734 | 425 | 658 | 536 | 707 | 667 |
| 64 unknowns, half | 24 | 956 | 2,168 | 420 | 775 | 586 | 641 | 650 |
| 64 unknowns, all | 24 | 1,107 | 2,106 | 283 | 719 | 541 | 587 | 508 |
| 16 unknowns, all | 24 | 172 | 305 | 116 | 198 | 182 | 184 | 187 |

Reading (parsing and elaborating) and checking together, as a ratio to `list`:

| Request | Lines | `list`, ms | `packed` | `thin` | `packed-raw` | `thin-raw` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 10 days | 6 | 46 | 0.79 | 0.64 | 0.77 | 0.61 |
| 28 days | 20 | 281 | 0.70 | 0.40 | 0.66 | 0.37 |
| 56 days | 45 | 2,046 | 0.77 | 0.22 | 0.66 | 0.16 |
| 84 days | 74 | 5,139 | 0.81 | 0.15 | 0.76 | 0.14 |
| 91 days | 86 | 6,670 | 0.83 | 0.16 | 0.79 | 0.14 |
| 5 exams | 24 | 403 | 0.91 | 0.69 | 0.84 | 0.67 |
| 7 exams | 60 | 2,492 | 0.87 | 0.47 | 0.86 | 0.45 |
| 64 unknowns, 1 in 16 | 24 | 1,437 | 1.06 | 1.31 | 1.00 | 1.29 |
| 64 unknowns, 1 in 4 | 24 | 1,349 | 1.17 | 1.71 | 1.21 | 1.81 |
| 64 unknowns, half | 24 | 1,386 | 1.26 | 2.03 | 1.16 | 2.07 |
| 64 unknowns, all | 24 | 1,401 | 1.31 | 1.92 | 1.22 | 1.89 |
| 16 unknowns, all | 24 | 294 | 1.28 | 1.70 | 1.23 | 1.71 |

- **The conversion is cheap by the recursor**: one pass over every row that the derivation uses is 39 to 70 ms on the long plans, 172 ms at most by recursion.
- **The exams gain less in the kernel**, 0.62 to 0.72. What is left there is mostly finding the guards in their list, which was held fixed.
- The single medians scatter by about a tenth. `thin-raw` isn't faster than `thin` on three of the controls.

**One line wrong**, timed once each, always the same refusal as today's. On the applications an early wrong line takes as long as today without zeros, and up to 139 ms longer with today's evidence, since `packed` packs every line first. A late one takes 0.18 to 0.82 of today's time.
On the controls over 64 unknowns a late wrong line costs more than the whole check of a right one, up to 0.9 s more than today: the reason shows the row that follows, and writing 64 numbers out from 64 terms looks through the terms 64 times. That could be done in one pass.

**Slower by more than 100 ms at the median:** each of the four controls over 64 unknowns, and with evidence without zeros the one over 16 unknowns (+204 and +210 ms, reading and checking). In single runs with an early wrong line: 84 and 91 days by `packed` (+117 and +139). `scripts/m150/recorded.txt` has all of them.

## 4. Short derivations

Step M141's 1,970, most of them dense. The kernel's check alone, sums of the medians:

| Lines | Derivations | `list`, ms | `packed` | `thin` | `packed-raw` | `thin-raw` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 489 | 2,686 | 0.88 | 0.85 | 0.83 | 0.80 |
| 2 to 5 | 1,019 | 9,480 | 0.95 | 0.90 | 0.90 | 0.86 |
| 6 to 10 | 436 | 7,494 | 0.97 | 0.90 | 0.92 | 0.87 |
| 11 to 15 | 26 | 757 | 1.00 | 0.91 | 0.96 | 0.90 |
| all | 1,970 | 20,417 | 0.95 | 0.89 | 0.90 | 0.86 |

The largest loss on one of them is 10 ms. They have few unknowns, so a full row is short, and step M23's check first makes a row of zeros for each line and adds to it. I think that this is why they gain. I haven't measured it by itself.

## 5. Memory

The peak of a process that does one check, less one that only loads the evidence, in MiB, medians of three. The process itself is about 1,740.

| Request | `list` | `packed` | `thin` | `packed-raw` | `thin-raw` |
| --- | ---: | ---: | ---: | ---: | ---: |
| 56 days | 142 | 64 | 52 | 50 | 42 |
| 91 days | 380 | 168 | 132 | 128 | 110 |
| 7 exams | 234 | 178 | 162 | 158 | 150 |
| 64 unknowns, no zeros | 63 | 117 | 103 | 109 | 101 |

## 6. Malformed evidence

All in `M150Tests`, by the kernel. **Only the packed row itself is accepted.** The same row with a zero, with a position twice, out of order, with a position that isn't there, or with a wrong number is refused at its line, and the reason shows the row that follows. The other reasons (a negative multiplier, no such row or line or unknown, a remainder, division by
zero, a contradiction that isn't one) are step M23's. A line of today's evidence with a wrong width would lose that fault when packed, so `checkPacked` looks at the width first and refuses as today.

## 7. What this doesn't show

- The checks were called directly. No public command was measured, and Tim's rule asks for that before a change of one (PR 1015).
- `thin-raw` was measured on evidence that a program made from today's. Nothing writes that form yet.
- The dense controls are made, and they are one shape: each line adds a guard.
- **First unmet obligation: finding the guards.** On the exams this is now the larger part. M112's tree found lines faster, and here it is the request's rows that are looked up again and again.

## 8. Running it again

`scripts/m121/run.sh DIR` makes the corpus (it needs the test modules that `Scan.lean` imports, built with `LAKE_ARTIFACT_CACHE=false`). Then `scripts/m150/run.sh OUT DIR/corpus.tsv` on an idle machine, about 12 minutes. `python3 -B scripts/m150/summary.py` prints every table again from the recorded times.

## 9. Checks

On the base, all exit 0: `lake build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the seven `scripts/check-*.sh`, `value_readers.py`, `import-bounds.py`, and `mypy --strict` for the three programs. The theorems use `propext` and `Quot.sound` at most. Left to CI: `scripts/test-checks.sh`.
