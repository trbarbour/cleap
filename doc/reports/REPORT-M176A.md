# Report on step M176A: `#logic_neg_confirm` reads written-out evidence directly

Base: main 492492c6. Tim decided this on 29 December 2026, on the result of [step M176](REPORT-M176.md). The reader: `Cleap/Bridge/M176Written.lean`. Tests: `Cleap/Tests/M176Tests.lean`. Trace: `doc/trace/M176A.md`. Measurement and plan: `scripts/m176a`.

## 1. Result

**`#logic_neg_confirm` confirms a long bakery in a quarter to a third of the time**, with the same theorem, axioms and proof. The evidence is written as before. Under Lean's ordinary limits:

| Evidence | Requests | Time, now to before |
| --- | ---: | ---: |
| bakeries from 45 days on | 4 | **0.25 to 0.33** |
| exams from 61 lines on | 3 | 0.51 to 0.53 |
| dense and other evidence, 20 to 29 lines | 6 | 0.52 to 0.74 |
| evidence of 1 to 15 lines | 623 | **0.73** together |

- **More fits Lean's limits.** Bakeries of 160, 180, 220 and 260 days and 12 exams stopped before and are accepted now. Nothing that was accepted is lost.
- **One refusal has other words**, as Tim was told before the decision (section 4).
- Evidence that isn't written out takes the time that it took (section 3).

## 2. How

Lean's elaborator solves for the type and the instance of each number in the evidence, one by one, and that was most of a long confirmation. `M176Written.elabEvidence` now reads a derivation that is written out from its syntax and builds the term. Lean elaborates each distinct number once. The term is the one that Lean gives, which the tests compare.

Whatever isn't written out goes to Lean as a whole, with its messages: a name, a call, a number bound by `let`, a sum or a certificate of the library, or a number that can't be made there.

**What doesn't change:** the kernel's check, which evidence is accepted, but for what a limit allows; the installed theorem and its axioms; the limits; the form of evidence. The reader isn't trusted. A wrong term would be other evidence, and the kernel checks that evidence and the theorem shows it.

**In the code**

- The reader moved from the study `M176Read` to `M176Written`, which the command can import. It is defined once. `written%` and `sparse%` stay private in `M176Read`.
- **The command as it was stays for comparison**, as `#m176_before`. The studies of steps M159, M165, M166 and M176 elaborate their evidence by Lean, as they did.

**Another design:** `written%` around the evidence, for the user to add. Nobody has to write anything with the reader in the command, and there is no case where Lean's way would be the better choice.

## 3. Before and after

`scripts/m176a/run.sh`, with six conditions fixed before in `PROTOCOL.md`. Medians of three rounds in ms. *Left to Lean* is the same evidence with a call as its last word, so the command reads everything and then hands it to Lean:

| Request | Lines | Before | Now | Ratio | Left to Lean, before | now |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 28 days | 29 | 473 | 247 | 0.52 | 467 | 457 |
| 45 days | 46 | 1,569 | 516 | 0.33 | 1,643 | 1,654 |
| 70 days | 71 | 3,706 | 1,087 | 0.29 | 3,740 | 3,723 |
| 91 days | 92 | 6,032 | 1,712 | 0.28 | 6,284 | 6,518 |
| 100 days | 101 | 8,994 | 2,269 | 0.25 | 7,940 | 8,571 |
| 5 exams | 25 | 462 | 303 | 0.65 | 461 | 474 |
| 7 exams | 61 | 2,444 | 1,241 | 0.51 | 2,459 | 2,471 |
| 9 exams | 113 | 7,901 | 4,179 | 0.53 | 8,008 | 8,263 |
| 10 exams | 145 | 13,948 | 7,411 | 0.53 | 25,153 | 23,679 |
| dense, 28 unknowns | 20 | 444 | 276 | 0.62 | 427 | 426 |
| dense, 56 unknowns | 20 | 1,453 | 974 | 0.67 | 1,502 | 1,582 |
| dense, 90 unknowns | 20 | 3,377 | 2,507 | 0.74 | 3,160 | 3,142 |
| filled, 26 unknowns | 25 | 513 | 299 | 0.58 | 490 | 509 |

| Condition | Result |
| --- | --- |
| 1. the same messages, theorem and axioms, but for the limit that a refusal quotes | held: one such refusal in 636 requests |
| 2. at most 0.75 on bakeries and exams from 45 lines on, at most 0.90 on short ones | held: at most 0.53, and 0.73 |
| 3. at most 1.03 on what is left to Lean, together | held: 0.996 |
| 4. no median over 100 ms slower | **failed in the counted run** for three requests whose evidence is left to Lean. It is scatter, see below |
| 5. nothing lost at Lean's ordinary limits | held |
| 6. the same answers in step M139A's 37 requests where checks stop | held: also the same proof terms |

**Wrong evidence** is refused sooner too: with line 0 wrong in 0.16 of the time (long) and 0.79 (short), with the last line wrong in 0.66 and 0.85.

**At the ordinary limits**, one run each, in s: 120 days 10.6 before and 2.8 now, 140 days 16.8 and 4.4, 11 exams 21.8 and 11.7. Accepted only now: 160 days in 4.5, 180 in 5.7, 220 in 11.9, 260 in 11.3 and 12 exams in 19.0.

**Three medians were over 100 ms slower**, each with evidence that is left to Lean: 9 exams (+255 ms), 91 days (+234) and 100 days (+631). Repeated in three more processes, in ms, before / now:

| | Again | Again | Again |
| --- | ---: | ---: | ---: |
| 9 exams | 8,003 / 8,086 | 8,455 / 9,227 (**+772**) | 10,250 / 10,251 |
| 91 days | 10,127 / 8,416 | 6,554 / 6,396 | 8,566 / 8,232 |
| 100 days | 8,347 / 9,231 (**+884**) | 9,891 / 10,541 (**+650**) | 9,448 / 7,974 |

The times of one command scattered from 6.3 to 10.6 s here, so I also counted the instructions of a process with one such command, which don't depend on the machine's load. In thousand millions: 57.4 before and 57.5 now for 100 days, 53.8 and 54.0 for 9 exams, 13.93 and 13.94 for 28 days. **So the extra work is at most 0.3%**, and the rest is scatter. I didn't count 91 days.

## 4. What a user can notice

- **One refusal quotes another limit.** For 10 exams with the last of 145 lines wrong, the command says as before "this evidence is refused, but the reason can't be read". Then it quotes the recursion depth and not the heartbeats, because it has more heartbeats left when it reads the reason.
- **An editor shows no type when the mouse is over a number of written-out evidence**, since Lean's elaborator doesn't visit it. I conclude this from the code and haven't tried it in an editor.

## 5. The tests

- `M176Tests` gives each kind of evidence to the command as it was and as it is: right, wrong in each line, of a wrong width, about one value, incomplete, of a wrong type, bound by `let`, behind a name or an opaque name, and where a check stops. Words, theorem and axioms have to be the same, and a refusal has to leave nothing behind.
- The tests of all earlier steps of this command pass unchanged.

## 6. Checks

    LAKE_ARTIFACT_CACHE=false scripts/m176a/run.sh DIR     # about an hour and a half, on an idle machine, with valgrind
    python3 -B scripts/m176a/summary.py                    # the tables, from the recorded times

All exit 0: `lake build --wfail` (3,792 jobs), `lake test`, `lake exe coverage`, `lake exe inventory`, the seven `scripts/check-*.sh`, `value_readers.py`, `import-bounds.py`, `mypy --strict`. Left to CI: `scripts/test-checks.sh`, the second kernel.

**First unmet obligation:** the kernel's check is now nearly all of a long confirmation.
