# Report: step CA36O (a limit on the steps of a policy)

30 December 2026 · Claude for Timothy Barbour · Brief CA36O in `doc/TASK-AGDA-CA36.md` (#1571) · Trace [`doc/trace/CA36O.md`](../trace/CA36O.md) · Base `001d878051e87f7514eb0b44309bd2989dde4260` · Sources [`agda/clients/CA36O/`](../../agda/clients/CA36O), [`agda/test/refused/CA36O/`](../../agda/test/refused/CA36O), [`agda/ca36o/`](../../agda/ca36o)

## 1. Answer

CA35O's reader limits commands, rows, refusals and the work of checking pages. Its policy, which decides how many rows to ask for next, was outside all limits. Here the policy is a program in a small language, and one allowance of steps pays for all its calls.

- **If the steps last,** the reader does exactly what CA35O's reader does.
- **If they run out,** the outcome is `undecided`. That is no grant, not even one of 0. The call uses no command, no row, no refusal and no work. The rows given out so far are the first ones of those that CA35O's reader gives, and that reader can go on from there.
- **(commands + 1) × s steps are always enough,** if s are enough for each call. The one more is for a last call after the commands are used up. Without it all rows can be there, and it isn't known why the reader stops.

Steps are never paid back. A page that passes gets the work of its checking back, but not the steps of the call that asked for it.

**Steps don't bound time.** One step may double a number, so numbers grow without a limit, and one operation on a large number is still one step. A million steps took 77 ms in one program and 416 ms in another (section 5). A limit on time needs a limit on the size of numbers, too.

## 2. How it works

`CA36O.Language` has the programs and `CA36O.Stepped` the reader. CA35O's modules are used as they are.

A program sees the four budgets that CA35O's policy sees, and the length of the last page if that was refused. It has two variables, `+` and `-`, a grant, a choice and a loop. It may run for ever.

One step is one statement, one test, or the end of a block. It is paid for before it is done. Comparisons are counted besides: they are the steps that compare two numbers.

| Program | What it grants | Steps for a call |
| --- | --- | --- |
| `always g` | g | 1 |
| `checkable` | CA35O's `affordable (blind all-at-once)`: all that can be checked, and 1 row after a refusal | 6 |
| `slow n g` | g, after it has counted to n | 3n + 3, of them n + 1 comparisons |
| `halving` | all rows, and after a refusal half of what was asked for | grows with what was asked for |
| `for-ever` | nothing | no number is enough |

**What is counted where:**

| Work | Limit |
| --- | --- |
| Steps and comparisons of the program | this step's allowance |
| Places of a page that are looked at, and the look-ahead | CA35O's units, rows + 2 for a right page |
| The one comparison of the reader for each page, of the grant with the rows that are left | none. At most one for each command |
| The work of whoever makes the pages | none. Only counted, in section 5 |

## 3. What is proved

For every program, whoever answers, and all numbers in the limits.

| Statement | Name |
| --- | --- |
| Up to the call in which the steps run out the reader does what CA35O's reader does. If that one goes on from there, the whole is what it does in one go | `Right.goes-on` |
| (commands + 1) × s steps never run out, if s are enough for each call | `enough` |
| Then the transcript is CA35O's from beginning to end | `as-before` |
| With any number of steps the rows are the first ones of CA35O's | `prefix` |
| So they are the first answers of the search, as many as the pages that passed were granted | `first-rows` |
| The steps of all calls and those that are left are the allowance. The comparisons are among them | `accounts`: `all-paid`, `few-compared` |
| There is one call for each command that is used, and at most one more, at the end | `calls-are`, `one-in-vain` |
| With more steps a call grants the same, and the additional ones are left | `Steps.more-steps` |
| What `always`, `slow`, `checkable` and `for-ever` do, for all numbers | `always-within`, `slow-takes`, `checkable-is`, `for-ever-is` |

CA35O's policy is a function that always answers. To compare the two, `limited m` runs the program with m steps for each call, and 0 stands for no answer. The theorems hold for every m that is no less than the allowance.

`checkable-is` needs that a refused page was asked for one row at least. The reader never asks for fewer.

**Not proved:** time, live data, the size of numbers, and that CA35O's units are what a machine does.

## 4. Small cases

The equation x + 2y = 4 with three answers. The program counts to 4 and grants one row, which takes 15 steps. All expected transcripts are written by hand in `Controls`.

| Commands | Looks | Steps | What comes | |
| ---: | ---: | ---: | --- | --- |
| 9 | 3 | 45 | three rows, and no more are left | no fourth call |
| 9 | 3 | 44 | two rows, then undecided | the third call needs its last step |
| 9 | 3 | 0 | undecided | |
| 2 | 3 | 45 | two rows, then `no-command` | the third call is paid, and no command is left for it |
| 2 | 3 | 30 | the same two rows, then undecided | |
| 0 | 3 | 15 | `no-command` | |
| 9 | 2 | 45 | `unfinished` | grant + 1 looks. A command and 15 steps are gone |

- **Grant + 2 looks** are enough for each page, since they come back (`three-calls`). With grant + 1 the first page isn't finished (`grant-and-one`).
- **A late invalid flag:** one right page, then two with a wrong flag for further rows. That flag is the last thing looked at. Each wrong page takes 3 looks, a refusal, a command and 15 steps (`late-flag`). With 60 steps the reader says that the refusals are used. With 59 it is undecided, with the same row (`late-flag-less`).
- **A grant of 0 is a decision.** `always 0` stops with `no-grant`, and `for-ever` is undecided (`stops-itself`).
- **Numbers grow:** 43 steps make 1,024 out of 1 (`large`).

**Checks that must fail,** each with an accepted neighbour in the same file: `OneStepLess`, a page that comes with one step less. `UndecidedAsNone`, an exhausted call that counts as a grant of 0. `GrantAndOne`, a page that passes with grant + 1 looks.

**The closed proofs are in `Controls`,** which no other module of the step imports. It is one of the roots in `agda/ca36o/roots.txt` and in the inventory. In a copy with one number changed, `caf2/run.sh roots` stopped there: `1024 != 1025`.

## 5. The compiled client

The model in `run.py check` runs programs statement by statement, with Python's own calls for blocks and an exception for a grant. It has no list of what is still to be done. What pages cost comes from CA35O's model. No proof is compiled in.

- **8,943 calls of programs,** most of them drawn: same grant, steps left and comparisons. In 2,750 the steps run out.
- **29,616 readers,** asked in 88,560 requests for the pages with the steps of each call, for all sums, and for CA35O's reader that goes on. All print what is expected. In 383 the steps run out after some rows, in 99 after a refusal. In 223 there are enough for each command, but not for the one more call.
- **The generated code** pays for a step before it looks at the statement, and it goes on only with what is left. GHC's own counts agree with the model in eight runs. Four of them:

| Run | Steps | Comparisons of the program | Pages made | Places looked at | Numbers tried by whoever answers |
| --- | ---: | ---: | ---: | ---: | ---: |
| Counts to 100, 1 row, 5 commands | 1,818 | 606 | 5 | 11 | 18 |
| The same with grant + 1 looks | 303 | 101 | 1 | 3 | 6 |
| Counts to 100, 10 rows, a wrong flag on 10 pages | 3,333 | 1,111 | 10 | 111 | 123 |
| Without an end, 10,000 steps | 10,000 | 5,000 | 0 | 1 | 3 |

In the first run, 303 of the steps are the last call without a command. The reader compares once for each page that is made. The work of whoever answers depends on how they do it, and steps don't limit it.

**Time and memory.** x + 2y with 20,000 rows, GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 3 ms. No run was stopped by a limit. All samples are in [`agda/ca36o/recorded/`](../../agda/ca36o/recorded).

| Pages and program | Rows | Steps | Median ms (range) | MB | Most live MB |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2,000 of 10, granted at once, CA35O's reader | 20,000 | | 12 (11 to 15) | 23 | 0.2 |
| The same here | 20,000 | 2,001 | 15 (13 to 16) | 24 | 0.2 |
| Counted to 10 first | 20,000 | 66,033 | 16 (14 to 18) | 32 | 0.2 |
| Counted to 1,000 first | 20,000 | 6,009,003 | 212 (164 to 252) | 826 | 0.2 |
| The same with steps for 20 calls | 200 | 60,060 | 7 (6 to 8) | 8 | 0.1 |
| 20,000 of 1, granted at once, CA35O's reader | 20,000 | | 34 (29 to 39) | 82 | 1.2 |
| The same here | 20,000 | 20,001 | 32 (31 to 43) | 87 | 1.2 |
| 2,000 of 10, all refused for the flag, counted to 10 first | 0 | 66,033 | 17 (16 to 22) | 48 | 0.3 |
| Without an end | 0 | 100,000 | 9 (9 to 14) | 9 | 2.7 |
| Without an end | 0 | 1,000,000 | 77 (73 to 104) | 93 | 28.8 |
| Doubles a number for ever | 0 | 100,000 | 17 (15 to 20) | 84 | 1.8 |
| Doubles a number for ever | 0 | 1,000,000 | 416 (398 to 511) | 7,090 | 19.1 |

MB are allocated. The most live data is from a separate run in which every collection is a complete one (`-G1`).

- **To count the steps costs little.** The ranges here and of CA35O's reader overlap for the same grants.
- **Doubling:** ten times the steps allocate 84 times as much.
- **Live data grow with the steps of a single call,** about 29 bytes for each. In the generated code the count of comparisons is a sum that isn't worked out before someone asks for it. It is let go when the call is over, so 2,000 calls with 3,003 steps each stay at 0.2 MB.

## 6. Limits

- Programs with numbers without a limit, as above. Someone who runs policies of others should also limit the size of numbers, or the time of the process.
- The live data of one long call. A strict count would remove them. It needs `Agda.Builtin.Strict`, which this core doesn't use.
- A program doesn't see the length of a page that passed. To measure it would be work that nobody counts.
- `undecided` doesn't say whether more steps would help. For programs with loops nothing can say that in general.
- One family of equations for the runs, and one compiler.

## 7. Recommendation

1. Keep `undecided` apart from a grant of 0. The one can be repeated with more steps, and the other is an answer.
2. Allow (commands + 1) × the steps for one call, and keep grant + 2 looks for each page. Both are enough, and one less of either isn't in the small cases.
3. For a policy without loops, such as `checkable`, a fixed small allowance does.
4. Before anyone takes programs from strangers, limit the size of numbers.
5. Nothing in Saved is changed, and no adoption is proposed.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca36o/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 001d878051e87f7514eb0b44309bd2989dde4260`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca36o/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=001d878051e87f7514eb0b44309bd2989dde4260 agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request. It was not run here.
