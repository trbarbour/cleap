# Report on step M176A: `#logic_neg_confirm` reads written-out evidence directly

Base: main 492492c6. Tim decided this on 29 December 2026, on the result of [step M176](REPORT-M176.md). The reader: `Cleap/Bridge/M176Written.lean`. Tests: `Cleap/Tests/M176Tests.lean`. Trace: `doc/trace/M176A.md`. Measurement and plan: `scripts/m176a`.

## 1. Result

**`#logic_neg_confirm` confirms a long bakery in about a third of the time**, with the same theorem, axioms and proof. The evidence is written as before. Under Lean's ordinary limits:

| Evidence | Requests | Time, now to before |
| --- | ---: | ---: |
| bakeries from 45 days on | 4 | **0.28 to 0.35** |
| exams from 61 lines on | 3 | 0.53 to 0.54 |
| dense and other evidence, 20 to 29 lines | 6 | 0.52 to 0.79 |
| evidence of 1 to 15 lines | 623 | **0.75** together |

- **More fits Lean's limits.** Bakeries of 160, 180, 220 and 260 days and 12 exams stopped before and are accepted now. Nothing that was accepted is lost.
- **One refusal has other words**, as Tim was told before the decision (section 4).
- Evidence that isn't written out takes the time that it took, as far as this machine can tell. Two of the frozen conditions about it failed in the counted run (section 3).
- **An editor shows the same as before** (section 4).

## 2. How

Lean's elaborator solves for the type and the instance of each number in the evidence, one by one, and that was most of a long confirmation. `M176Written.elabEvidence` now reads a derivation that is written out from its syntax and builds the term. Lean elaborates each distinct number once. The term is the one that Lean gives, which the tests compare.

Whatever isn't written out goes to Lean as a whole, with its messages: a name, a call, a number bound by `let`, a sum or a certificate of the library, or a number that can't be made there.

**So does evidence in redefined notation.** A client can give lists, pairs, brackets, `⟨…⟩`, `.name` or numbers another meaning, with `macro_rules` or `elab_rules`. Lean's term follows that, so the command leaves the evidence to Lean if any macro or elaborator for this notation comes from outside Lean's own modules. [Step M185](https://github.com/trbarbour/cleap/pull/1458) found that the first version of this step ignored such a change. The kernel would then have checked other evidence than Lean reads there. Numbers belong to the notation because a client's meaning may depend on how one is written, such as `0x7` (found by Codex). An instance that gives a number another value needs no such rule, since Lean elaborates each distinct number.

**What doesn't change:** the kernel's check, which evidence is accepted, but for what a limit allows; the installed theorem and its axioms; the limits; the form of evidence. The reader isn't trusted. A wrong term would be other evidence, and the kernel checks that evidence and the theorem shows it.

**In the code**

- The reader moved from the study `M176Read` to `M176Written`, which the command can import. It is defined once. `written%` and `sparse%` stay private in `M176Read`.
- **The command as it was stays for comparison**, as `#m176_before`. The studies of steps M159, M165, M166 and M176 elaborate their evidence by Lean, as they did.

**Another design:** `written%` around the evidence, for the user to add. Nobody has to write anything with the reader in the command, and there is no case where Lean's way would be the better choice.

## 3. Before and after

`scripts/m176a/run.sh`, with six conditions fixed before in `PROTOCOL.md`. Eight rounds in two processes, in which the command that comes first alternates. Medians in ms. *Left to Lean* is the same evidence with a call as its last word, so the command reads everything and then hands it to Lean:

| Request | Lines | Before | Now | Ratio | Left to Lean, before | now | difference in a pair, median | pairs where now is slower |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 28 days | 29 | 549 | 287 | 0.52 | 483 | 482 | -2 | 4 of 8 |
| 45 days | 46 | 1,803 | 638 | 0.35 | 2,213 | 1,982 | -2 | 4 of 8 |
| 70 days | 71 | 3,886 | 1,144 | 0.29 | 3,909 | 3,990 | +21 | 6 of 8 |
| 91 days | 92 | 7,408 | 2,121 | 0.29 | 6,164 | 6,311 | +105 | 6 of 8 |
| 100 days | 101 | 7,546 | 2,115 | 0.28 | 7,672 | 7,657 | -14 | 2 of 8 |
| 5 exams | 25 | 542 | 367 | 0.68 | 553 | 567 | +18 | 6 of 8 |
| 7 exams | 61 | 2,481 | 1,318 | 0.53 | 3,043 | 3,171 | +76 | 7 of 8 |
| 9 exams | 113 | 10,352 | 5,600 | 0.54 | 11,174 | 11,001 | -387 | 2 of 8 |
| 10 exams | 145 | 14,764 | 7,798 | 0.53 | 14,807 | 14,324 | -343 | 2 of 8 |
| dense, 28 unknowns | 20 | 435 | 287 | 0.66 | 443 | 439 | -2 | 4 of 8 |
| dense, 56 unknowns | 20 | 1,551 | 1,080 | 0.70 | 1,503 | 1,507 | -0 | 4 of 8 |
| dense, 90 unknowns | 20 | 4,140 | 3,261 | 0.79 | 4,256 | 4,207 | +103 | 5 of 8 |
| filled, 26 unknowns | 25 | 476 | 299 | 0.63 | 487 | 489 | +11 | 6 of 8 |

All together, what is left to Lean takes 0.987 of the time before (median of the eight rounds, which go from 0.85 to 1.12).

**The conditions**, in the counted run of three rounds, which came first:

| Condition | Result |
| --- | --- |
| 1. the same messages, theorem and axioms, but for the limit that a refusal quotes | held: one such refusal in 636 requests |
| 2. at most 0.75 on bakeries and exams from 45 lines on, at most 0.90 on short ones | held: at most 0.57, and 0.75 |
| 3. at most 1.03 on what is left to Lean, together | **failed**: 1.083 |
| 4. no median over 100 ms slower | **failed**: six requests that are left to Lean (+124 to +2,185 ms), and the dense one with 90 unknowns (+649) |
| 5. nothing lost at Lean's ordinary limits | held |
| 6. the same answers in step M139A's 37 requests where checks stop | held: also the same proof terms |

**Conditions 3 and 4 failed on a machine whose times scattered by a third and more.** The same request took 7.1 to 9.9 s before in different rounds. That is why the pairs above were added, as the review in PR 1440 asks. In pairs, the dense request with 90 unknowns is faster now in all eight.

**No request whose evidence is left to Lean is over 100 ms slower in every comparison.** In the eight pairs the median difference was +105 ms for 91 days and +103 for the dense request with 90 unknowns, and 7 exams were slower in seven pairs. So these three got 20 more pairs:

| Left to Lean, 20 more pairs | Before | Now | Difference in a pair, median | Pairs where now is slower |
| --- | ---: | ---: | ---: | ---: |
| 7 exams | 4,563 | 3,915 | -93 | 7 of 20 |
| 91 days | 7,169 | 6,605 | +22 | 12 of 20 |
| dense, 90 unknowns | 3,493 | 3,436 | -38 | 7 of 20 |

**The extra work is at most 0.2%.** The instructions of a process with one such command, which don't depend on the load of the machine:

| Left to Lean | Before | Now | More |
| --- | ---: | ---: | ---: |
| 28 days | 15,776,477,275 | 15,792,005,033 | 0.098% |
| 91 days | 50,493,806,065 | 50,577,305,607 | 0.165% |
| 100 days | 58,492,480,657 | 58,606,361,852 | 0.195% |
| 9 exams | 54,930,792,421 | 54,990,896,454 | 0.109% |
| dense, 90 unknowns | 36,263,248,187 | 36,254,602,951 | -0.024% |

So the work itself doesn't explain the slower medians. I can't say what does: memory and other load on the machine aren't in these counts.

An earlier version of the reader, without what section 4 says about editors, failed condition 4 too: +234 to +631 ms on three requests that are left to Lean, and 100 days was again slower in two of three repeats. Its records are in commit 450c3a06.

**Wrong evidence** is refused sooner too: with line 0 wrong in 0.16 of the time (long) and 0.81 (short), with the last line wrong in 0.64 and 0.85.

**At the ordinary limits**, one run each, in s: 120 days 10.8 before and 2.8 now, 140 days 14.8 and 3.7, 11 exams 20.9 and 11.0. Accepted only now: 160 days in 5.0, 180 in 6.0, 220 in 12.5, 260 in 14.3 and 12 exams in 18.9.

## 4. What a user can notice

- **One refusal quotes another limit.** For 10 exams with the last of 145 lines wrong, the command says as before "this evidence is refused, but the reason can't be read". Then it quotes the recursion depth and not the heartbeats, because it has more heartbeats left when it reads the reason.
- **An editor shows the same as before.** The first version of this step lost it: Lean's server gave no types and descriptions for the parts of written-out evidence, and no jumps to definitions. The reader now tells the editor what it read at each part, as Lean's elaborator does. I asked Lean's server for the hover text and the definition at each part of two pieces of evidence, for the command before and now, and the answers were the same. "Find references" finds the constructors in it. This costs 6 ms for 28 days, 50 for 100 days and 80 for 10 exams, and all times in section 3 include it.

## 5. The tests

- `M176Tests` gives each kind of evidence to the command as it was and as it is: right, wrong in each line, of a wrong width, about one value, incomplete, of a wrong type, bound by `let`, behind a name or an opaque name, and where a check stops. Words, theorem and axioms have to be the same, and a refusal has to leave nothing behind.
- `#hovers` in `M176Tests` compares what an editor shows at every place of the evidence, for the command before and now, with the function that Lean's server uses. One case has brackets, signs and a list of more than 32 parts.
- Redefined notation: a list written backwards, a pair with another constant and `0x7` for 1 are accepted as before, and `⟨…⟩` with a client's elaborator and a client's minus sign go to Lean. Each test fails without the check.
- The tests of all earlier steps of this command pass unchanged.

## 6. Checks

    LAKE_ARTIFACT_CACHE=false scripts/m176a/run.sh DIR     # about two hours and a half, on an idle machine, with valgrind
    python3 -B scripts/m176a/summary.py                    # the tables, from the recorded times

All exit 0: `lake build --wfail` (3,792 jobs), `lake test`, `lake exe coverage`, `lake exe inventory`, the seven `scripts/check-*.sh`, `value_readers.py`, `import-bounds.py`, `mypy --strict`. Left to CI: `scripts/test-checks.sh`, the second kernel.

**First unmet obligation:** the kernel's check is now nearly all of a long confirmation.
