# Report on step M176: evidence elaborated in less time

Brief: `doc/TASK-LEAN-AFTER-1314.md`, M176 (PR 1379). Base: main 5a3df3da925f27308e7ec899c02aec2e32423e3e. Theory: `Cleap/Bridge/M176Compact.lean`. The two readers: `Cleap/Bridge/M176Read.lean`. Tests: `Cleap/Tests/M176Tests.lean`. Trace: `doc/trace/M176.md`. Measurement and plan: `scripts/m176`.

**No public command, default, limit or form of evidence changes.**

## 1. Result

**The zeros in the text aren't what costs the time, so a form without them isn't needed. Reading today's text directly saves as much**, and it gives the same term. `#logic_neg_confirm` itself, given its evidence in three ways, under Lean's ordinary limits:

| Evidence | Requests | Today's text, read directly | A new form without zeros |
| --- | ---: | ---: | ---: |
| bakeries from 45 days on | 7 | **0.30 to 0.37** of today | 0.29 to 0.39 |
| exams from 61 lines on | 3 | 0.57 to 0.61 | 0.53 to 0.60 |
| dense and other long evidence, 14 to 29 lines | 17 | 0.56 to 0.85 | 0.58 to 0.91 |
| evidence of 1 to 15 lines | 623 | **0.73** together | 0.75 together |

- Every accepted request has the same theorem and axioms.
- **More evidence fits Lean's limits.** Bakeries of 160, 180, 220 and 260 days and 12 exams stop today and are accepted with either form. Nothing is lost.
- **Condition 1 of the plan failed in one place**: for a wrong derivation of 145 lines the refusal quotes another of Lean's limits (section 5).
- Condition 3 failed for evidence that is left to Lean, probably by chance (section 5). The short form fails its own condition too, as I expected: it was to save another 10% on every long request, and does so on one of ten.

**Proposal, for Tim to decide:** `#logic_neg_confirm` reads evidence that is written out directly, and leaves everything else to Lean as today. Nobody has to write anything differently. The short form stays a study.

## 2. Where the time went

A confirmation of 91 days took 5.3 s. Reading the evidence was 3.4 s of it, the kernel's check 1.4 s and parsing 0.03 s.

Lean elaborates evidence as it does any term. For each of the 8,500 numbers it makes unknowns for the type and the instance, and solves for them, although each can only be an integer. In a profile, finding instances took 0.9 s and other elaboration 1.7 s. That most of the numbers are 0 plays no part: with 90 unknowns, evidence with 8% and with 95% of its numbers other than 0 makes the same 10.8 million small objects.

`written%` reads the same syntax into a value of the type `Derivation`, and builds the term from that. Lean elaborates each distinct number once, so an instance that changes what a number means still counts. The 3.4 s become 0.03 s. The rest of the command gets faster as well, 0.15 to 0.06 s, because equal numbers are now one shared object in place of thousands of copies.

## 3. The two terms

- **`written% w`** has today's text for `w`. If all of it is written out, the term is Lean's own: also the parts bound by `let` that Lean makes of a list with more than 32 entries. If anything isn't, such as a name, a call or a number bound by `let`, Lean elaborates the whole as before, with its own messages. The same holds if a number that is written out can't be made there. An instance for a number may be a local variable.
- **`sparse% n ⟨[⟨rule, ([(position, number), …], constant)⟩, …], end⟩`** lists only the numbers that aren't 0. The term is the expansion to today's type.

Nothing here is trusted. A term that is built wrongly is other evidence, and the kernel checks that evidence and the theorem shows it.

**What is proved about the expansion** (`M176Compact`; at most `propext` and `Quot.sound`)

| Asked | Theorem |
| --- | --- |
| exact expansion | `rowOf_ok`: at each position the number that was written there, or 0. `derivationOf_packed`: a derivation packed and expanded is the same |
| indices out of range and repeated positions are rejected | `rowOf_ok_iff`, `rowOf_error_iff`: a row is accepted exactly if it has neither, and the first flaw is named. `derivationOf_error` names line and pair |
| wrong widths | `n` is one number for all rows. If it isn't the request's, the command refuses the evidence as today (tested) |

**Other designs**

- *Give each number its type in the text*, `(0 : Int)`. Lean still elaborates each one, and the text gets longer.
- *Decode a string or a big number in the kernel.* It would need a new theorem about the decoder in every proof, for a part that takes 0.03 s now.
- *Keep `sparse%` for its shorter text.* It is a second notation to learn, and the finder prints today's form. It saves 25 ms of parsing at 100 days, and costs up to 55 ms more on dense evidence.

## 4. Measured

`scripts/m176/run.sh`, with seven conditions fixed before in `PROTOCOL.md`. 27 long and dense requests, 20 of them new, five rounds with an order that turns; 623 short ones, three rounds. Medians in ms, as today / `written%` / `sparse%`:

| Request | Whole command | Parsing | Evidence | Kernel's check |
| --- | ---: | ---: | ---: | ---: |
| 45 days | 1,226 / 448 / 412 | 9 / 7 / 4 | 844 / 10 / 9 | 461 / 432 / 434 |
| 60 days | 2,291 / 683 / 729 | 15 / 15 / 6 | 1,552 / 17 / 16 | 712 / 719 / 711 |
| 91 days | 5,299 / 1,687 / 1,613 | 34 / 34 / 9 | 3,369 / 28 / 25 | 1,364 / 1,406 / 1,427 |
| 100 days | 6,631 / 2,020 / 1,921 | 42 / 37 / 10 | 4,028 / 32 / 30 | 1,610 / 1,757 / 1,637 |
| 7 exams | 2,068 / 1,251 / 1,100 | 14 / 14 / 13 | 944 / 19 / 21 | 1,036 / 1,148 / 1,143 |
| 10 exams | 12,208 / 7,215 / 7,359 | 66 / 65 / 44 | 4,900 / 68 / 79 | 6,872 / 6,661 / 6,801 |
| dense, 90 unknowns | 3,003 / 2,541 / 2,537 | 7 / 6 / 36 | 775 / 13 / 39 | 2,391 / 2,303 / 2,384 |

| Condition | Result |
| --- | --- |
| 1. the same messages, theorem and axioms | **failed in one place**, section 5 |
| 2. `written%` at most 0.75 on bakeries and exams from 45 lines on, at most 1.02 on short ones | held: at most 0.61, and 0.73 |
| 3. no median over 100 ms slower | **failed** for four requests where `written%` leaves the evidence to Lean; one of them stays slower when repeated, section 5 |
| 4. at most 3% more where `written%` leaves the evidence to Lean | held: 0.7% more in the sum |
| 5. no more heartbeats, no acceptance lost | held: 100 days need 11.5 million small objects in place of 83 million, where Lean's limit is 200 million |
| 6. at most 5% more memory | held: 1 to 3% less |
| 7. the short form at most 0.90 of `written%` on each long bakery and exam | **failed**: 0.88 to 1.14, and only 7 exams are below 0.90 |

**Wrong evidence** is refused sooner too: with line 0 wrong in 0.21 of the time (long) and 0.81 (short), with the last line wrong in 0.70 and 0.85.

**At Lean's ordinary limits**, one run each, in s:

| Request | Today | `written%` | `sparse%` |
| --- | ---: | ---: | ---: |
| 120 days | 8.2 | 2.6 | 2.4 |
| 140 days | 13.3 | 3.5 | 3.3 |
| 160 days | stops after 15.1 | 4.1 | 4.7 |
| 180 days | stops after 13.1 | 5.6 | 5.2 |
| 220 days | stops after 12.5 | 7.8 | 7.5 |
| 260 days | stops after 13.3 | 11.5 | 10.9 |
| 11 exams | 19.5 | 11.4 | 13.0 |
| 12 exams | stops after 30.4 | 19.3 | 19.8 |

**Peak memory** of a process with one command, in MiB, median of three; in brackets what is above a process that only declares the request:

| Request | Today | `written%` | `sparse%` |
| --- | ---: | ---: | ---: |
| 91 days | 2,252 (343) | 2,192 (284) | 2,174 (265) |
| 9 exams | 2,719 (827) | 2,647 (755) | 2,641 (749) |
| dense, 90 unknowns | 2,304 (387) | 2,287 (369) | 2,287 (369) |

Every single time is in the `.tsv` files of `scripts/m176`, and all tables are in `recorded.txt`.

## 5. The losses and differences

**Another limit is quoted.** For 10 exams with the last of 145 lines wrong, all three ways say "this evidence is refused, but the reason can't be read". Then Lean says why its reading of the reason stopped: today at the heartbeats, with either new form at the recursion depth, since more heartbeats are left. The verdict is the same. The first counted run ended there, as the plan said. After that, the program recorded such a difference and went on, but only where the evidence is refused and a limit is quoted. The program looked only at whether the later way refuses, not at both. That could have hidden a lost acceptance, but `other.tsv` would show it, and it has only this wrong derivation. It looks at both now. The plan's text says what was run before and after. It is the only one in 650 requests (`other.tsv`).

**Four medians were over 100 ms slower**, all with evidence that begins with `let`, which `written%` leaves to Lean. I repeated them in three more processes. In ms, today / `written%`:

| Request | Counted run | Again | Again | Again |
| --- | ---: | ---: | ---: | ---: |
| 80 days | 4,010 / 5,385 (**+1,376**) | 4,049 / 3,878 | 3,956 / 4,080 (+124) | 4,161 / 3,741 |
| 10 exams | 12,061 / 12,346 (**+285**) | 13,786 / 14,920 (+1,134) | 12,230 / 12,414 (+184) | 12,047 / 12,571 (+524) |
| dense, 90 unknowns | 1,477 / 1,614 (**+137**) | 1,682 / 1,760 | 1,631 / 1,627 | 1,489 / 1,586 |
| 45 days | 1,099 / 1,298 (**+199**) | 1,670 / 1,706 | 1,278 / 1,333 | 1,186 / 1,129 |

**10 exams was over 100 ms slower in all four processes, and I can't show by the clock that this is chance.** I take it for chance, because both ways do the same work there: `written%` sees the `let` in 0.1 ms and hands the same text to Lean. In a separate run of 80 days the two made 72,744,454 and 72,744,465 small objects, 11 apart, while their times were 0.5 s apart.

The dearest case is evidence that is written out but for its very last word. I timed that reading alone: 7 ms for 10 exams, 5 ms for 80 days and 1 ms for the other two.

**The reader was rewritten in form after the run**, because the keyword check doesn't allow `partial def` in it. The review of PR 1420 then found that it refused numbers whose instance is a local variable, which Lean accepts. It accepts them now, and hands evidence to Lean where a number can't be made. The terms are the same. Repeated with the reader before that last correction (`after.tsv`, three rounds), reading the evidence takes 12 ms for 48 days and 13 ms for the densest request, where it took 11 and 13, and both make at most 6,000 small objects more, of 200 million. All other times in this report are of the first form.

## 6. What isn't covered

- Evidence with anything that isn't written out takes the time that it took. The finder's output is all written out.
- The times are of one machine. Medians move by up to 18% there.
- The comparison is with today's public command, by the text of its evidence. How the reader would be built into the command, and its tests there, belong to a later step.

## 7. Checks

    LAKE_ARTIFACT_CACHE=false scripts/m176/run.sh DIR      # about an hour and a half, on an idle machine
    python3 -B scripts/m176/summary.py                     # the tables, from the recorded times

All exit 0: `lake build --wfail` (3,606 jobs), `lake test`, `lake exe coverage`, `lake exe inventory`, the seven `scripts/check-*.sh`, `value_readers.py`, `import-bounds.py`, `mypy --strict` on the two programs. Left to CI: `scripts/test-checks.sh`, the second kernel.

**First unmet obligation:** the kernel's check is now nearly all of a long confirmation, and it is what a faster confirmation would have to shorten next. The reader is private until Tim decides.
