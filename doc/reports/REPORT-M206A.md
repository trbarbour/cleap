# Report M206A: `#logic_neg_confirm` refuses wrong evidence sooner

Base: main 89e97f47. Tim decided this on 1 January 2027, on the result of [step M206](REPORT-M206.md). Theory: `Cleap/Bridge/M206Lazy.lean`. Command: `M19Confirm.lean`. Tests: `M206Tests.lean`. Trace: `doc/trace/M206A.md`. Measurement and rules: `scripts/m206a`.

## 1. Result

**With a wrong first line `#logic_neg_confirm` takes about three quarters of the time**, and right evidence takes what it took. Words, theorem and axioms are the same in every request compared. Under Lean's ordinary limits, from syntax to message:

| Evidence | Requests | Now to before | Before, a second time | Older to before |
| --- | ---: | ---: | ---: | ---: |
| first line wrong, long | 13 | **0.741** | 0.991 | 0.954 |
| first line wrong, new | 8 | **0.809** | 0.988 | 1.080 |
| middle line wrong | 21 | 0.967, 0.999 | 0.988, 0.989 | 1.278, 1.298 |
| last line wrong | 21 | 0.985, 0.985 | 1.006, 0.981 | 1.477, 1.556 |
| right, long | 13 | 1.044 | 0.993 | 3.376 |
| right, new | 8 | 0.979 | 0.989 | 2.761 |
| right, dense | 62 | 1.021 | 0.985 | 2.307 |
| right, 1 to 15 lines | 623 | 0.939 | 0.995 | 1.359 |

*Before* is the command from step M203A to this step, *older* the one until step M203A.

**What step M203A lost is back**: a wrong first line is now refused at least as soon as by the older command, in all 21 requests. With 10 exams it takes 398 ms, where it took 679 before and 414 in the older command.

## 2. What changed

- **`M19Confirm.checked` has the kernel compute `confirmMixed`**, or `confirmMixedAny` where the request is about every value. For the first 16 lines it looks a row up only when a line asks for it. It makes step M203's trees only if those lines follow and there are more.
- `confirmMixed_eq` and `confirmMixedAny_eq` prove for every request and all evidence that this is `confirm` and `confirmAny`. So the theorem states what it stated.
- **The second try of step M203A stays**: after a stop at the recursion depth the older check decides if a line adds up more than 500 rows, or if the user's depth limit is below Lean's. `withReserve` has that once, for the command and the studies.
- The check before is `treesChecked`, and `#m203_one` runs it for comparison. `#m206_mixed` is gone, since the public command is that now.
- The form that looks every row up so is a study, and moved to `M206Every`, so that the command doesn't import it.

**What a user can notice**: if the evidence is behind an `opaque` constant, the command shows the kernel's own error, which names the check. It is `M206Lazy.confirmMixedAny` now. The lemma behind the theorem names it too.

## 3. Where checks stop

Step M139A's 37 requests, the two commands in turns, six counted runs each. **Every answer is the same**, and none is 100 ms slower: `scripts/m206a/answers.txt`.

## 4. Conditions

Fixed before the counted run, in `scripts/m206a/PROTOCOL.md`.

| | |
| --- | --- |
| 1. the same answers everywhere | held |
| 2. a wrong first line: at most 0.90 of before, and no median over 100 ms slower than older | held |
| 3. otherwise at most 1.05 of before in each set | held |
| 4. no median over 100 ms slower than before | **broken by four medians of three rounds**, and by none of them when repeated |

**The four**: 90 unknowns with a last constant of 95, right evidence, +140 ms, and with the last line wrong +177; 84 unknowns, last line wrong, +271; 70 days, last line wrong, +145. Each was slower in two of three rounds. The command before broke the limit three times against itself, by up to 402 ms. **Over eight rounds** the four are +13, +6, +31 and +3 ms, so I count them as scatter.

**Large requests**, once each under the ordinary limits: all six are accepted. 13 exams took 4.0 s, 3.6 s before and 27.0 s in the older command.

The three with 160, 220 and 300 days took 0.4 to 1.2 s longer than before in that one run. So I ran them again for eight rounds: 160 days take 1.25 s now and 1.36 s before, and 220 days 2.02 s and 1.93 s, where the command before, a second time, took 2.18 s. I stopped that run before 300 days, since a round of it takes minutes. **So for 300 days there is only the one run: 6.8 s now and 5.6 s before.**

## 5. Tests

- `M206Tests` compares the public command with the commands until steps M206A and M203A, on every kind of evidence and refusal, and where a check stops.
- `M166ATests`, `M203ATests` and `M127Tests` name the new check. `M203ATests` still has the older check decide for long sums and low depth limits.
- `M207Tests` keeps the first depth failure of `#m203_one`.

## Commands

```
lake build Cleap.Tests.M206Tests
LAKE_ARTIFACT_CACHE=false scripts/m206a/run.sh DIR    # about an hour, on a machine that does nothing else
python3 -B scripts/m206a/tables.py                    # the tables, from the recorded runs
```
