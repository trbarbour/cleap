# Report: step M39 (when should a command try the finder of step M30?)

25 December 2026 · brief: `doc/TASK-LEAN-AFTER-625.md`, M39 (PR 654) · base: main b28f1b61, Lean 4.36.0 · module: `Cleap/Bridge/M39When.lean` · tests: `Cleap/Tests/M39Tests.lean` · measurement: `scripts/m39`, with the protocol that was fixed first in `PROTOCOL.md` · trace: `doc/trace/M39.md`

**Try M30 only where today's command finds nothing, before the kernel confirms that.** Don't put it first. This advice is provisional, and it is for Tim to decide. This step changes no command.

- **After today's command nothing that it answers changes.** That is proved, down to the evidence and the numbers shown (`after_same`). On the 25 checked-in requests that only M30 answers, the time falls from 1.7 s to 1.1 s at the median.
- **Before today's command M30 saves little, and changes what is shown.** On the 123 checked-in requests that both answer it saves 0.05 s at the median. Another result is shown on 3 of the 41 requests for any result that both answer with yes.
- **M30 needs a bound on its numbers before it is adopted anywhere.** None of its limits covers them. With a coefficient of 200,000 it ran for 105 s and found nothing, where today's command answers in 0.6 s.
- **Reading the reply costs more than M30 could save.** The command reads its reply by reduction in `Meta`, and that takes longer than the kernel. If it ran the search as a program instead, the 25 requests would take 0.1 s with M30. That is a simulation.
- **M27 alone answered none** of 1,600 new hard requests.

## 1. The plans

| Plan | What runs | How its time was found |
| --- | --- | --- |
| `today` | The command's reply is read by reduction in `Meta`. Then the kernel repeats the search and confirms the answer, or that there is none | measured |
| `first` | M30 where the request is eligible, and the kernel checks its evidence. Otherwise `today` | measured |
| `after` | The same reading. Where it finds nothing, M30 is tried, and its evidence replaces the kernel's replay | **simulated**: a sum of stages from the two above |
| `late` | All of `today`, then M30 where it had no answer | **simulated** |

All four are private models, built from step M33's harness and theorems without a change. `today` is a lower bound for `#logic_neg_show`, which also confirms the full status, the cuts and the reasons: on the 216 client requests the real command takes 1.2 to 2.4 times as long at the median, by class.

`after` was also run whole on the client requests. It took 99% of its sum at the median, 110% at the 95th percentile and 130% at most.

**Eligible** is a request with defined inputs, a term in the grammar where the rows leave nothing out, and a value whose equation is read. It asks for one answer, not for all rules that apply, and supplies none of its own.

## 2. What is proved

| Statement | Meaning |
| --- | --- |
| `after_same` | Where today's command has an answer, `after` gives that very reply |
| `first_after`, `first_keeps` | Both places answer the same requests in the same way, and lose no answer of today |
| `first_unasked` | A request that isn't eligible keeps today's reply, the reasons of a miss included |
| `eligible_defined`, `eligible_alone` | M30 isn't asked at an undefined input, for a list, or where an answer is supplied |
| `point_eligible` | For any result, a point that M30 has for an eligible request is always accepted on the term |
| `cuts_length` | For one guard with one unknown, one rounding step makes a list as long as the coefficient, less one |

**These are about replies, not about time.** If a shared time limit stops one search, the plans can answer different requests.

## 3. Answers, and what a user would see

| Set | Both answer | Only M30 | Only today: eligible, not eligible | Neither |
| --- | ---: | ---: | ---: | ---: |
| Client, 216 | 123 | 25 | 0, 56 | 12 |
| Narrow, 3,000 | 2,811 | 34 | 151, 0 | 4 |
| Wide, 1,000 | 446 | 324 | 169, 0 | 61 |
| Equalities, 2,000 | 1,779 | 180 | 24, 0 | 17 |
| Neighbours, 1,800 | 1,458 | 83 | 242, 0 | 17 |
| Permuted, 1,800 | 1,354 | 246 | 146, 0 | 54 |

No two plans contradict each other. **The generated sets don't count as client requests.**

**What `first` changes where both answer:**

| Shown today | With `first` |
| --- | --- |
| A result, for any result | Another result on 3 of 41 client requests, 192 of 696 narrow, 24 of 47 wide, 19 of 77 with equalities. For example `three(100, 40)` shows 60 and not 80 |
| Private numbers | Other numbers on 9 more client requests |
| Where the result comes from ("least", "shared", "one unknown") | Not said: a point has no such law |
| The rule and its certificate | A derivation, on all 72 client requests that both answer with no |

**What `after` changes:** only replies without an answer. The kernel then confirms M30's answer, and no longer that the table has no certificate. So the message mustn't say so.

**Special requests of the clients:**

- **Choices:** none of the 20 terms with choices is eligible. The command's sources of results answer 9 of them and its rules 9.
- **Hints or an own checker:** of 7 requests, 3 are eligible. M30 answers them without the hint, and one of them, `badHint`, is open today.
- **A supplied answer (3 request lines) or a list of all rules (1 line):** excluded by `eligible_alone`. They weren't timed as such.
- **The grammar is stricter than needed.** M30 would answer 8 requests that aren't eligible. Today's command answers all 8.

## 4. Cost

Median, 95th percentile and most, in milliseconds.

**The 216 client requests**, in one process, each the median of three runs:

| Class | Today | `first` | `after` |
| --- | ---: | ---: | ---: |
| Both answer, 123 | 112, 1,050, 4,240 | 59, 113, 178 | as today |
| Only M30, 25 | 1,660, 9,510, 25,800 | 80, 161, 590 | 1,080, 5,190, 14,500 |
| Only today, not eligible, 56 | 193, 1,360, 8,100 | 211, 1,470, 10,600 | as today |
| Neither, 12 | 43, 1,090, 1,090 | 58, 1,080, 1,080 | 48, 1,130, 1,130 |

**Whole commands in new processes:** step M33's sample of 171 requests three times, and a new random draw of 180 once. A request that took over 20 s was run once.

| Class | Today | `first` | `after` |
| --- | ---: | ---: | ---: |
| Sample, both answer, 67 | 328, 2,320, 12,000 | 124, 247, 295 | as today |
| Sample, only M30, 35 | 24,300, 64,300, 103,000 | 164, 208, 267 | 13,800, 35,700, 59,700 |
| Sample, only today, 44 | 659, 7,500, 54,100 (39 eligible); 336, 1,460, 1,460 (5 others) | 707, 7,520, 51,900; 344, 1,430, 1,430 | as today |
| Draw, both answer, 133 | 186, 3,640, 23,400 | 75, 202, 258 | as today |
| Draw, only M30, 14 | 32,300, 75,000, 75,000 | 148, 263, 263 | 18,000, 44,600, 44,600 |
| Draw, only today, 11 | 514, 3,610, 3,610 | 542, 5,600, 5,600 | as today |

**In 41 more of the 351 requests `today` had no end**, all but one of them wide. 4 passed 120 s. On 37 the reduction in `Meta` needs more than the recursion depth that `#logic_neg_show` allows itself. These are missing from the table, so it flatters `today`. `first` ended on 34 of the 41, within 0.35 s. The kernel isn't the obstacle: in step M33 it replayed several of the same searches in 30 to 45 s. The generated systems have no generated command, so I can't say that the real one fails there.

**The 70 shared successes of step M33** are these 67, one that passed 120 s and 2 that aren't eligible. The kernel takes 117 ms at the median for today's replay and 36 ms for M30's evidence. Step M33 had 132 and 32.

**Where the time goes**, medians on the client requests:

| Stage | Both answer | Only M30 |
| --- | ---: | ---: |
| Today: read the reply by `Meta` | 69 | 910 |
| Today: replay in the kernel | 44 | 754 |
| Today: the same search as a program, in the interpreter | 0.5 | 10 |
| M30: is it eligible, by `Meta` | 22 | 25 |
| M30: read the rows, by `Meta` | 15 | 22 |
| M30: search, in the interpreter | 0.2 | 0.3 |
| M30: convert the evidence | 0.04 | 0.04 |
| M30: check in the kernel | 21 | 29 |

M30's search is the smallest part. **Reading the request costs 40 ms**, and step M33 hadn't counted it, because its harness had the numbers already.

**What M30 costs where it doesn't help.** I give the stages before its evidence, since the difference of two whole runs is mostly noise: single replays of 8 s varied by 2.5 s.

| Request | Added time: median, 95%, most | As a part of today, at the 95th percentile |
| --- | ---: | ---: |
| Client, not eligible, `first` | 33, 45, 66 | 34% |
| Sample, eligible, only today answers, `first` | 133, 233, 240 | 40% |
| Client, both without an answer, either plan | 5, 39, 39 | 46% |
| Sample, eligible, both without an answer (3), either plan | 93, 99, 99 | 0.5% |

**Memory** beyond an empty process, on the sample: 36 MB for `today`, 13 MB for `first` at the median; 7.6 GB and 3.3 GB at most.

**If the command decided by the program** and not by `Meta` (simulated, the kernel's replay stays):

| Client requests | Today | Today by the program | `after` by the program |
| --- | ---: | ---: | ---: |
| Both answer, 123 | 112 | 44 | 44 |
| Only M30, 25 | 1,660 | 776 | 106 |

On the 35 requests of the sample that only M30 answers it is 24.3 s today and 0.6 s with both. A command must first be able to run the request as a program. Step M33 did that for all 216, but had to write out terms and some checkers to get them compiled.

## 5. The challenge

Four new families of 200 systems, each once with a planted contradiction and once moved to have a solution. M30 ran on all 1,600, M27 wherever M30 stopped and on 20 of each file.

| Family | M30: contradiction found | M30: solution found | M30, compiled: most | M27, compiled: most |
| --- | ---: | ---: | ---: | ---: |
| 40 to 70 guards | 200 of 200 | 182 of 200 | 4 ms | 1.0 s |
| Circles of 15 to 30 unknowns | 200 | 200 | 3 ms | 22 s |
| 8 to 12 unknowns, planted sum | 200 | 36 | 161 ms | 352 ms |
| Coefficients in the thousands | 200 | 95 | 213 ms | 1.6 ms |

**No request is answered by M27 alone**, so `only-m27.tsv` is empty. M30 stopped 287 times, and M27 had no answer there either.

**M30's cost follows the size of the numbers.** Its rounding tries every divisor up to the largest coefficient (`cuts`), before any limit is looked at. The coordinator passed on that step M45 met the same. I then added the requests `2c · a = 2c · b + c`, which have no solution:

| c | Today | `first` |
| ---: | ---: | ---: |
| 1,000 | no, 0.9 s | no, 0.25 s |
| 10,000 | no, 0.6 s | no, 3.9 s |
| 100,000 | no, 0.6 s | no, **106 s**: M30 stops after 105 s, then today's command answers |
| 1,000,000 | no, 1.1 s | over 120 s |

With coefficients in the thousands from the family above, M30 lost 2.9 s in the interpreter at worst, on a request that today answers in 0.5 s. **A bound on the request's numbers isn't quite enough**: M30 divides derived facts too, and sums can have larger coefficients. The check belongs in the finder, before the list is made. The client requests and the sets of step M33 have small coefficients, so they don't show this.

## 6. The rule, and what I suggest

The protocol's rule, step by step:

1. No contradiction, and no lost answer.
2. `after` saves 45% at the median on the 49 open requests that M30 answers; a third was asked for. Where M30 stops it adds at most 0.5%, but only 3 such requests could be measured, since `today` had no end on 7. **Requests that aren't eligible exceed the 5% that I had set**: up to 46% of a short time, 39 ms at most.
3. `first` saves 53 ms at the median on shared client requests; 100 ms were asked for. So it isn't better than `after`.
4. No request needs M27.
5. Only 25 client requests are eligible and open today, and there is no record of real users. **So the advice is provisional.**

For Tim to decide, if M30 goes into the command:

- **P1. Put it after the command's search and before the kernel's confirmation of a miss.** The place after that confirmation (`late`) only adds time.
- **P2. Give the finder a limit on its divisors first.** Until then a single large number can stop a command for minutes, in either place.
- **P3. Look at how the command reads its reply.** Running the search as a program would save more than any place for M30, for all requests. It would also remove the 37 requests that `Meta` couldn't read, where `after` fails as `today` does. It needs its own step, which must show how a request is run and that the kernel still confirms everything. The rows and the grammar could be read the same way.
- **P4. Don't add M27 as a second stage.** It stays a comparison.

P1 also needs the rule for derivations that step M38 looks for.

## 7. Checks, trusted inputs, and what is open

| What the brief asks | Evidence |
| --- | --- |
| Inputs, limits and measures frozen first | `PROTOCOL.md`, `corpus.sha256`, `draw.tsv`, in the first commit |
| Three plans, simulated costs labelled | sections 1 and 4 |
| Search, conversion and kernel apart | section 4; `Plans.lean` |
| Shared successes, misses, outside the grammar, hints, choices | sections 3 and 4 |
| Answers, sources and changed observables | sections 2 and 3; `M39Tests` `another_result`, `another_evidence` |
| Median, 95th percentile and worst losses by class | section 4; `summary.txt` |
| M27 on fresh adversarial rows, an archive | section 5; `only-m27.tsv` |

**Commands:** `scripts/m39/run.sh DIR`, about four hours. **Raw data:** `cold.tsv`, `warm.tsv`, `show.tsv`, `worst.tsv` and `summary.txt` in `scripts/m39`.

**Changed after the protocol was fixed**, and noted there: the stage that reads the rows; which requests M27 runs on, since it needs up to 22 s for one; the family with large numbers; how a request that needs a larger recursion depth is counted.

**Machine:** a cloud container with 4 processors, Intel Xeon at 2.60 GHz, 15 GB, with nothing else running during the timings.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M39Tests` and required for each theorem of the measurement.

**Trusted:** Lean's kernel for every theorem. For counts and times, also the compiler, the interpreter and the scripts.

**Run locally**, all with exit code 0, before main was merged again: `lake build --wfail` (2,252 jobs), `lake test`, `lake exe coverage`, `lake exe inventory`, `check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`, and `mypy --strict` on the scripts. After the merge: the build, the inventory and the text checks. **Left to CI:** `scripts/test-checks.sh a`, `b`, `c` and `d`.

**Open:** requests from users; the real command on wide systems; a limit inside M30's finder.
