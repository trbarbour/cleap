# Report on step M166A: `#logic_neg_confirm` checks a derivation on rows without zeros

Base: main d131e82a. Tim decided this on 28 December 2026, on the result of [step M166](REPORT-M166.md): the faster check for all evidence, without step M159's rule. Theory: `Cleap/Bridge/M166Rows.lean`. Tests: `M166ATests.lean`, `M166Tests.lean`. Trace: `doc/trace/M166A.md`. Measurement and plan: `scripts/m166a`.

## 1. Result

**`#logic_neg_confirm` confirms a long derivation in about three quarters of the time**, with the same words, theorem and axioms in all 729 requests that I compared. Under Lean's ordinary limits:

| Evidence | Requests | Time, now to before |
| --- | ---: | ---: |
| bakeries and exams from 45 lines on | 5 | **0.76** (0.74 to 0.78) |
| shorter bakeries and exams | 2 | 0.77 |
| dense evidence | 62 | 0.79 |
| evidence of 1 to 15 lines | 623 | 0.96 |

No accepted request is 100 ms slower at the median. The loss that Tim was told of before he decided is there: 8 of the 685 dense and short requests need up to 3.7% more heartbeats.

**What doesn't change:** which evidence is accepted, but for what a limit allows; the installed theorem and its axioms; the words of every answer, with the exception in section 4; the limits; the form of evidence.

## 2. How

`M19Confirm.checked` asks the kernel for `confirmRowsAny … = true` in place of `confirmAny … = true`, or `confirmRows` for `confirm` where the request is about one value. These make each row of the request from its guard, without the zeros, and pack the lines of the derivation. `confirmRows_eq` and `confirmRowsAny_eq` prove for every request and all evidence that they are equal to `confirm` and `confirmAny`. So the theorem states what it stated, and one step of its proof goes through the equation.

The theory moved from the study `M166Guards` to `M166Rows`, which the command can import. It is defined once.

**The former check stays for comparison**, as `M159Confirm.plainCheck` and the private command `#m159_before`. The studies and programs of steps M159, M165 and M166 use it where they compared with the command.

**Other designs**

- *Step M159's rule in addition.* It would keep the former check for dense evidence, where 8 of 685 requests need up to 3.7% more heartbeats. It costs a look at the evidence with special cases of its own. Tim decided against it.
- *State the lemma as `confirm … = true` and put the equation in its proof.* Then the lemma has the former statement, but the kernel meets the equation while it checks a type, and a refusal comes as another kind of error. The command tells a refusal from a stop by that kind, so the plain statement is safer.

## 3. What the command does and costs, before and after

`scripts/m166a/run.sh`, with the claims fixed before in `PROTOCOL.md`.

**Where checks stop** (step M139A's 37 requests, two checkouts in turns, six counted runs a side). Every answer is the same:

| Evidence | Before and now | Requests |
| --- | --- | ---: |
| right | accepted, the same theorem and axioms | 4 |
| right | undecided | 8 |
| wrong | refused, the same reason | 22 |
| wrong | refused, the reason can't be read | 1 |
| wrong | undecided | 2 |

In the counted run two of them were over 100 ms slower, and `run.sh` reported that as a failed claim. I repeated the six requests with right evidence for `boxes` twice, as the protocol says. In ms:

| Right evidence, undecided | Counted run | Again | Again |
| --- | ---: | ---: | ---: |
| at 5,001 | 433 to 648 (**+215**) | 567 to 648 (+81) | 652 to 541 (-112) |
| at 1,000,000,001 | 442 to 666 (**+224**) | 623 to 528 (-95) | 540 to 535 (-5) |
| at 7,001 | 488 to 530 (+42) | 512 to 660 (**+148**) | 547 to 490 (-57) |

None is slower in all three, and the same request takes 430 to 650 ms with the former check alone. So I take these for scatter between processes. All 37 together have a median ratio of 1.06 in the counted run, and the six repeated ones 1.10 and 0.92.

**Under ordinary limits** (692 requests, one process, the two checks in turns, five rounds for the long ones and three for the short):

| | Requests | Before, ms | Now, ms | Ratio |
| --- | ---: | ---: | ---: | ---: |
| Bakeries and exams from 45 lines on, the whole command | 5 | 25,824 | 19,636 | 0.760 |
| the kernel's check in it | 5 | 14,329 | 8,057 | 0.562 |
| Dense, the whole command | 62 | 62,026 | 48,840 | 0.787 |
| the kernel's check in it | 62 | 46,503 | 33,929 | 0.730 |
| Short, the whole command | 623 | 26,245 | 25,220 | 0.961 |
| the kernel's check in it | 623 | 16,602 | 15,493 | 0.933 |

- **Wrong evidence**, one run each: with line 0 wrong 0.96, 0.97 and 0.99 of the time before, in the order of the table, and with the last line wrong 0.87, 0.86 and 0.98.
- Ten of these single runs were over 100 ms slower, up to 391 ms. Repeated three times (`again.tsv`), none is over 100 ms slower at the median. The largest is `dense-16-100` with the last line wrong, 810 to 890 ms.
- **More heartbeats**: 7 dense requests over 6 to 12 unknowns, 9 to 83 units more, and one short one, 2 units more of 276. They are the ones of step M166. Lean's limit is 200,000, and these need at most some 3,500.
- Every single time is in `scripts/m166a/long.tsv` and `short.tsv`, the tables are in `recorded.txt`, and the 37 are in `answers-recorded.txt`.

## 4. What a user can notice

- **One text differs.** If the evidence is behind an `opaque` constant, the kernel can't compute it, and the command shows the kernel's own error, as before. That error quotes the check, which is now called `M166Rows.confirmRowsAny` there. `M166ATests` has it.
- The lemma behind the theorem says `confirmRowsAny … = true`. Whoever reads the proof term sees one more step.
- With a `maxHeartbeats` that is set within 3.7% of what a small dense request needs, evidence can stop that was accepted before. Wide requests need less than before.

## 5. The tests

- `M166Tests` compares four commands on every kind of evidence and refusal: the public one, the former check and step M166's two. They have to say the same and leave the same theorem and axioms.
- `M166ATests` shows what the kernel computes for the public command (about every value, about one, and for evidence that is no derivation), and that the theorem states `AbsentBy`.
- `M139Tests` compared the study's proof with the command's. The statement is still the same, the proof isn't, because the study keeps the check that it was made with.
- `M127Tests` interrupts what the command asks the kernel, and asks the new check now.
- The tests of steps M19, M48, M98, M107A, M128A and M139A pass unchanged.

## 6. Checks

    LAKE_ARTIFACT_CACHE=false scripts/m166a/run.sh BEFORE DIR      # about an hour and a half, on an idle machine
    python3 -B scripts/m166a/summary.py                            # the tables of section 3

All exit 0: `lake build --wfail` (3,590 jobs), `lake test`, `lake exe coverage`, `lake exe inventory`, the seven `scripts/check-*.sh`, `value_readers.py`, `import-bounds.py`, `mypy --strict` on the two programs. The theorems use at most `propext` and `Quot.sound`. Left to CI: `scripts/test-checks.sh`, the second kernel.

**First unmet obligation:** elaborating the evidence is the largest part of a long confirmation now. Only another form of evidence makes that shorter.
