# Report M199: guards divided before the first search for a change of an input

Brief: `doc/TASK-LEAN-AFTER-1508.md`, M199. Base: main 001d8780 (#1569). Rules fixed before the run: `scripts/m199/PROTOCOL.md`. Proofs: `Cleap/Bridge/M199Tighten.lean`, checked examples: `Cleap/Tests/M199Tests.lean`. Records: `scripts/m199/data`; tables:
`scripts/m199/summary.txt`.

## Result

The plain reply of `#logic_neg_find` divides each guard by the common divisor of its coefficients before its first search. `(changing := x)` doesn't. `tighten.patch` lets it, by one line in `M167Seek.Question.ask`.

**The brief expected time and no new answers. It is the other way round**:

- **On the four recorded cohorts nothing changes**: 4,300 replies are the same word for word.
- **On 24 new desks whose guards have large common divisors, all 12 open lines get a full answer**: no number of this input helps, proved. None is lost, none is wrong. Those 80 commands take 13.8 s instead of 26.5.
- **The 35 slower commands of step M189A get nothing back.** For the 15 without a better answer the search does the same work as before (heartbeats +0.0 to +0.2%). Nine of the 15 were noise in the first place (section 3).

The answers are safe either way: the kernel checks the evidence on the guards as written, and the number on the query itself.

**Recommendation**: adopt the one line. It settles requests that are open today, and both parts of the command would then search the same way. That is a question for Tim. This step changes no command.

## 1. What is proved

The input `x` is one more unknown of the guards, with a coefficient of its own. So a guard's common divisor can change once a number is put in for `x`.

| | |
| --- | --- |
| `fixed_tight` | Divide before or after the number is put in: the same whole numbers satisfy the guard as at that number in the written one |
| `tight_fixed` | If it is divided after, it doesn't matter whether it was divided before. The two rows are equal, whatever the new divisor is |
| the premise of `tight_fixed` | An unknown has to be left. `3 · x ≤ 7` alone gives the constants -1 and -4 at `x = 1` (`zero_differs`). They still say the same |
| `asked_sol` | A question about a range has the same solutions with divided guards |
| `whole_plain`, `one_plain` | **Where no guard has a common divisor, it is the same search**, question by question, with the same evidence |
| `fits` | Two checked answers never contradict each other, whichever search proposed them: two exact numbers are equal, and a proved bound is never beyond an exact number |

Examples: `6x + 3·need ≤ 7` has the divisor 3, and 6 once `need` is 1 (`grows_same`); `6x + 5·need ≤ 7` has none before and 6 after (`later`). Controls: dividing without rounding the constant up is wrong (`careless_wrong`), and the derivation from the divided guards is
refused on the written ones until the divisions are put in front (`lifting`; step M205 proves that this always suffices). The axioms are `propext` and `Quot.sound`.

**Not proved**: that no answer is lost. The first search gets other rows, and it could stop where it didn't. The plain reply has the same exposure since step M170A, and its second search gets the written guards for that reason. No line was lost here.

## 2. The cohorts

| Requests | Replies | Changed | Better | Worse | Wrong |
| --- | ---: | ---: | ---: | ---: | ---: |
| `any`: 56 hard desks without alternatives | 336 | 0 | 0 | 0 | 0 |
| `value`: the same, one requested number | 112 | 0 | 0 | 0 | 0 |
| `m180a`: requests with alternatives | 932 | 0 | 0 | 0 | 0 |
| `m188a`: requests about one number | 2,920 | 0 | 0 | 0 | 0 |
| new desks, any result | 192 | 9 | 9 | 0 | 0 |
| new desks, one requested number | 32 | 3 | 3 | 0 | 0 |

**Newly opened directions: none.** On the old desks 38 lines of `any` and 9 of `value` are incomplete today, and they still are. No guard there has a common divisor above 7.

The new desks (seed 199) have divisors from 1,200 to 9,000. The search on the written guards may try 1,000 divisions. The 12 better lines:

- `three1`, `three7`, `three13`, such as `4421·x2 + 30947·x1 + 1 ≤ 4421·x0 ≤ 4421·x2 + 30947·x1 + 2268`. Today: "at least 3 less is needed (5), and whether that is enough is undecided". Now: "no number helps".
- `linked1`, `linked5`, `linked7`, such as `3500·need + 1 ≤ 7000·x0 ≤ 3500·need + 1207`. Here the input is in the guards, and their divisor grows from 3,500 to 7,000 when it is known. Today: "at least 15 more is needed (23)", undecided. Now: "no number helps".

All four kinds of desk were drawn before anything was run, and the judge knows the right answers from the guards alone. It noticed all 2,378 wrong answers that were made from right ones. **These desks were made to have large divisors. They say nothing about how often that happens.**

## 3. The 35 losses of step M189A

The 35 commands were asked again with the search from before step M189A and with today's, alternating, three times.

| | commands | without the second search | with it | more heartbeats with it |
| --- | ---: | ---: | ---: | --- |
| with a better answer | 20 | 9.3 s | 15.2 s | all |
| without one, a real loss | 6 | 6.8 s | 8.5 s | 18 to 42% |
| without one, no loss | 9 | 15.7 s | 15.3 s | 0.0% |

- **The six**: `long_held14`, `drawn3`, `drawn6`, `drawn19`, `trap1`, `drawn11`, each with any result and `need`. The second search runs and stops as well. It is called because a division wasn't tried. The guards divided first have none left of their own, and the search still ends there, so it is a division of a derived fact.
- **The nine**: `long_no` (two), `long_held15`, `long_held16`, `long_held2`, `long_held1`, `long_held14` with a requested number, `drawn5` and `drawn15` with a requested number. Both sides do the same work to 0.0%. Step M189A had measured noise.
- 26 of the 35 are more than 100 ms slower again.

Among the 20, tightening saves 24% and 16% of the heartbeats for `drawn20`, and at most 2.4% for the others.

## 4. Times

The whole command, one process, nothing else running, medians of three.

| | commands | today | tightened | heartbeats |
| --- | ---: | ---: | ---: | ---: |
| step M189A's, a guard has a common divisor | 76 | 48.1 s | 47.5 s | -0.7% |
| step M189A's, none has: the same search, proved | 148 | 139.4 s | 134.9 s | +0.1% |
| new desks | 80 | 26.5 s | 13.8 s | |

The second line shows the noise of this machine: 3% in the sum, and from -722 to +298 ms in one command. **Seven commands are more than 100 ms slower by the clock**: `long_held12` 298, `drawn2` (one number) 291, `long_held1` 181, `long_held11` (one number) 178, `drawn17` 162
and 122, `long_held15` (one number, `cap`) 102. Their heartbeats differ by 0.0 to 0.3%, and five of the seven have no common divisor, so there it is the same search. No new desk is slower by 100 ms, and 28 are faster by more.

By the rule in the protocol time alone is no reason to change: the 15 don't get half of their loss back. The new answers are.

## 5. Limits

- **First unmet obligation**: a proof that no answer is lost, or a request that loses one.
- The six real losses stay. A cheaper way to tell beforehand that a second search will stop would be a step of its own.
- How often users write guards with large common divisors isn't known. Boxes, prices in cents and minutes per day are the examples that led to step M174.

Again: `python3 scripts/m199/measure.py tables scripts/m199/data`.
