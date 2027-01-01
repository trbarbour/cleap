# Report: step CA37O (a largest number for a policy)

31 December 2026 · Claude for Timothy Barbour · Brief CA37O in `doc/TASK-AGDA-CA37.md` (#1637) · Trace [`doc/trace/CA37O.md`](../trace/CA37O.md) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` · Sources [`agda/clients/CA37O/`](../../agda/clients/CA37O), [`agda/test/refused/CA37O/`](../../agda/test/refused/CA37O), [`agda/ca37o/`](../../agda/ca37o)

## 1. Answer

CA36O limits the steps of a policy, and a step may still double a number. So a million steps could work on numbers of 300,000 bits. Here a program also gets a largest number M.

- **No number above M is made.** A sum m + n is refused if M - m < n, and that is worked out with numbers up to M. A numeral of the program or an input is compared with M each time it is used.
- **`too-large` is an end of its own.** It is no grant of 0, and it isn't `undecided`: more steps don't help. The step in which it happens is paid, and the others are left.
- **If no number is too large,** the reader does exactly what CA36O's does. If one is, the rows so far are the first ones of CA36O's, and that reader can go on from there.
- **The cost is bounded.** s steps make at most 5s operations. If one operation costs no more than the size of the largest number in it, they cost at most 5s times the size of M.
- **2^s × K is always enough as M** for s steps, if all numerals and inputs are at most K. One needs almost that much in the worst case: a program with 7 steps makes 32 out of 1.

**Found on the way:** the limit alone didn't bound the memory. The count of the operations was a sum that nobody had worked out yet, and it held on to every large number: 518 MB for a limit of 100,000 bits. Now each test of a program works the count out first. That takes a choice with two equal branches, not `Agda.Builtin.Strict`, and leaves 2 MB (section 5). CA36O's reader has the same weakness with its own count.

## 2. How it works

`CA37O.Bounded` runs CA36O's programs, unchanged, with M, and `CA37O.Reader` is CA36O's reader with the additional end. The landed modules are used as they are.

| In a step | Operations |
| --- | --- |
| A numeral or an input is used | 1 comparison with M, also if it was used before |
| A variable is used | none. It never holds more than M |
| m - n | 1 subtraction |
| m + n | the subtraction M - m, 1 comparison, and the addition only if it fits |
| A test | 1 comparison |

A large input that the program doesn't read refuses nothing, and neither does a numeral behind the grant.

`Bounded.Run` leaves open what is kept of the operations. The client counts them. The proofs list them with their numbers, and `counts-are` says that the client's count is that of the list.

## 3. What is proved

For every program, M, all limits, and whoever answers.

| Statement | Name |
| --- | --- |
| A call grants what CA36O's grants, with as many steps left, or is undecided where that one is, or a number was too large | `Against.agrees` |
| 2^s × K is enough as M | `never`; for the reader `Right.never-any` |
| An M that was enough for a call can be raised | `larger-limit` |
| Every sum that is made and every operand of a sum or difference is at most M, and so is the smaller number of each comparison | `Costs.all-small` |
| No grant is above M | `small-grant` |
| At most five operations for a step | `few` |
| They cost at most 5s times the size of M, for every size that grows with the number | `cost-is` |
| The reader does what CA36O's does up to the call in which a number is too large. If that one goes on from there, with the steps from before that call, the whole is what it does in one go | `Right.goes-on` |
| With sufficient M the transcript is CA36O's from beginning to end, also if the steps run out | `as-before` |
| Otherwise the rows are the first ones of CA36O's | `prefix` |
| So they are the first answers of the search, as many as the pages that passed were granted | `first-rows` |
| The steps of all calls and those that are left are the allowance, and there are at most five operations for each step | `accounts` |

Transcripts are compared without the counts, since CA36O counts only the tests.

**Not proved:** that GHC's numbers cost what `cost-is` assumes, time, and live data. The other number of a comparison may be above M: an input or a numeral that is refused. It was there before.

## 4. Small cases

All expected results are written by hand in `Controls`. `four-times` makes 36 out of the 9 rows that are left.

| Program | M | Steps | Result |
| --- | ---: | ---: | --- |
| `four-times` | 36 | 3 | grants 36 |
| | 35 | 3 | too large, 1 step left |
| | 35 | 99 | too large, 97 steps left |
| | 35 | 1 | undecided |
| | 36 | 2 | undecided |
| Grants the work, which is 1,000 | 999 | 1 | too large |
| `always 3`, with the same input | 3 | 1 | grants 3 |
| `always 0` | 0 | 1 | grants 0 |
| `for-ever` | 1 | 9 | undecided |

For the reader, x + 2y = 4 with three answers, and `eight-times`, which makes 16 in its third call and grants one row with 5 steps:

| M | Commands | Steps | What comes |
| ---: | ---: | ---: | --- |
| 16 | 9 | 15 | three rows |
| 15 | 9 | 15 | two rows, then too large, with 1 step left (`one-less`) |
| 16 | 9 | 14 | two rows, then undecided (`one-step-less`) |
| 15 | 9 | 14 | two rows, then too large |
| 16 | 2 | 15 | two rows, then `no-command` (`last-call`) |
| 15 | 2 | 15 | two rows, then too large, in the call that has no command left |

After a refusal, too, the refused page, its command and its looks stay paid (`refusal`).

**Checks that must fail,** each with an accepted neighbour in the same file: `OneLess`, three pages with an M that is one too small. `TooLargeAsNone`, a large number that counts as a grant of 0. `TooLargeAsUndecided`, one that counts as a wish for more steps.

**The closed proofs are in `Controls`,** which no other module of the step imports. It is in `agda/ca37o/roots.txt` and in the inventory. In a copy with one number changed, `caf2/run.sh roots` stopped there: `36 != 37`.

## 5. The compiled client

The model in `run.py check` runs programs with Python's own calls for blocks and exceptions for the ends. It adds first and then compares with M. CA36O's own model says what comes without the limit. No proof is compiled in.

- **12,000 calls:** the same grant or end, steps left, and numbers of comparisons and of sums. In 2,421 a number is too large. In 5,967 others the largest number that was there is just enough as M, and one less is too little. 2^s × K was always enough.
- **39,488 readers,** asked in 118,464 requests for the pages, for the sums, and for CA36O's reader that goes on. In 3,576 a number is too large: in 126 after some rows, in 185 after a refusal, and in 448 in a last call without a command.
- **GHC's own counts** of steps, operations and pages asked for agree with the model in seven runs, such as 1,818 steps with 3,648 operations and 5 pages.

**Time and memory.** x + 2y with 20,000 rows, GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 3 ms. No run was stopped by a limit. All samples are in [`agda/ca37o/recorded/`](../../agda/ca37o/recorded).

| Pages and program | M | Steps | Median ms (range) | MB | Most live MB |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2,000 of 10, granted at once, CA36O | | 2,001 | 11 (10 to 12) | 24 | 0.2 |
| The same here | 2^62 | 2,001 | 10 (10 to 11) | 24 | 0.2 |
| Counted to 10 first, CA36O | | 66,033 | 13 (12 to 13) | 32 | 0.2 |
| The same here | 2^62 | 66,033 | 16 (15 to 17) | 56 | 0.2 |
| Counted to 1,000 first, CA36O | | 6,009,003 | 157 (156 to 159) | 826 | 0.2 |
| The same here | 2^62 | 6,009,003 | 414 (402 to 425) | 2,956 | 0.2 |
| Without an end, CA36O | | 1,000,000 | 70 (66 to 76) | 93 | 28.8 |
| The same here | 2^62 | 1,000,000 | 49 (48 to 50) | 316 | 0.1 |
| The same with counts that aren't worked out | 2^62 | 1,000,000 | 495 (473 to 503) | 404 | 87.8 |
| Doubles for ever, CA36O | | 1,000,000 | 394 (376 to 403) | 7,090 | 19.1 |
| The same here: too large | 2^62 | 189 | 4 (3 to 5) | 0.2 | 0.1 |
| The same here: too large | 2^100,000 | 300,003 | 186 (169 to 191) | 2,383 | 2.0 |
| The same with counts that aren't worked out | 2^100,000 | 300,003 | 724 (700 to 745) | 2,411 | 518.0 |

MB are allocated. The most live data is from a separate run in which every collection is a complete one (`-G1`). Only for the two rows with counts that aren't worked out it is from GHC's usual collections, and may be more. Complete ones took more than a minute there.

- **A step costs about 2.6 times as much** as in CA36O if the program does nothing but count: 69 instead of 26 ns. If the policy grants at once no difference is measured.
- **Doubling for ever** ends after 189 steps.

**One call that has made a number of so many bits and goes on to subtract and add with it:**

| Bits of M | Steps | Median ms | MB | Most live MB |
| ---: | ---: | ---: | ---: | ---: |
| 60 | 100,240 | 11 | 49 | 0.1 |
| 1,000 | 104,000 | 12 | 51 | 0.1 |
| 10,000 | 140,000 | 21 | 107 | 0.2 |
| 100,000 | 500,000 | 353 | 3,777 | 2.0 |

Up to 1,000 bits the size hardly matters.

## 6. What still costs without a limit

**Reading the program.** M is asked about when a numeral is used. By then someone has turned digits into a number, and that isn't a step. `CA31O.Program.all-numbers` adds one digit after the other, so the work grows with the square of the length. The policy `always n` with M = 9:

| Digits of n | Median ms (range) | MB | The same without working out the numeral |
| ---: | ---: | ---: | ---: |
| 1,000 | 3.8 (3.1 to 4.0) | 0.6 | 3.2 ms, 0.2 MB |
| 4,000 | 4.4 (4.3 to 5.1) | 4.6 | 3.2 ms, 0.7 MB |
| 16,000 | 22.5 (21.6 to 24.3) | 57.9 | 4.5 ms, 2.7 MB |

A single numeral that is refused at the first step costs 20 ms here. The length of a program isn't limited either. Limit the length of the text before anyone reads it. The same is true of the limits, which come from the caller.

**The producer of the pages.** As in CA35O and CA36O, its work is counted in none of the limits. The reader bounds only how many pages it asks for, how many rows each may have, and how many places of its lists are looked at. The search behind a page, a list that is made before it is sent, and the numbers in the rows are the producer's. M says nothing about them.

**Inside the reader** some work isn't in the counts: one comparison of the grant with the rows that are left for each command, and four tests for zero at each test of the program, which work out the counts and the variables.

## 7. Other limits

- M doesn't say which M would do. Neither `too-large` nor `undecided` promises that a larger limit helps.
- That the counts are worked out is a property of what GHC makes of a choice with equal branches. It is measured, and not proved. A compiler could merge the branches and drop the choice.
- One family of equations for the runs, and one compiler.

## 8. Recommendation

1. For programs of strangers use both limits, and an M of about 1,000 bits or less. Then a step costs about the same whatever its numbers are.
2. Limit the length of a program's text, too, before it is read.
3. Keep the three ends apart: a grant of 0 is an answer, `undecided` asks for more steps, and `too-large` for a larger M.
4. Use the choice with equal branches wherever a core without `Strict` keeps a count in a long loop. CA36O's client would gain from it.
5. Nothing in Saved is changed, and no adoption is proposed.

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca37o/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base d9903a84b871aaf2d4d1d959928b16f54725d6b1`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca37o/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=d9903a84b871aaf2d4d1d959928b16f54725d6b1 agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request. It was not run here.
