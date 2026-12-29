# Report: step CA33O (a next page whose length depends on the last reply)

29 December 2026 · Claude for Timothy Barbour · Brief CA33O in `doc/TASK-AGDA-CA33.md` (#1378) · Trace [`doc/trace/CA33O.md`](../trace/CA33O.md) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` · Sources [`agda/clients/CA33O/`](../../agda/clients/CA33O), [`agda/test/refused/CA33O/`](../../agda/test/refused/CA33O), [`agda/ca33o/`](../../agda/ca33o)

## 1. Answer

**The next length can be chosen by any function of the last checked reply, and the reader still ends.** CA32O needed the whole list of lengths before the first page. Here a policy is asked before each page. It sees the last page that passed and, if a later one was refused, the reason and its length.

**What makes it end is a finite number of commands.** Each question uses one, also if the page is refused. A policy that asks again for ever uses them all and then stops. Nothing is demanded of a policy.

**Whoever answers, the rows that were given out are right.** A refused page changes nothing but the number of commands. A page that passes always gets further, so no more pages pass than rows were left.

**A transcript is a list again.** CA32O's reader, with right pages and the lengths that passed as its list, gives the same pages and the same state.

**With right answers, as many commands as rows are always enough** if the policy never gives 0 after a page that passed. With refusals more are needed: one for each.

**No row left and search ended are told apart.** The reader says `rows-left`, `none-yet` (the fuel cut the search, more may come) or `none-ever`. For the last it is proved that no larger fuel gives another row.

## 2. How it works

`run` keeps what CA31O and CA32O keep: the question that all pages so far answer, the next number and both flags. In each step it looks at four things, in this order.

1. Is a further row there? If not, it ends with `no-more-rows`, and the policy isn't asked.
2. What does the policy give? At 0 it ends with `no-grant`, and nobody is asked for a page.
3. Is a command left? If not, it ends with `no-command` and the length that was wanted.
4. Is the page right? CA29O's `verdict` checks it against the next question. If not, the policy hears the reason and may choose again.

Each end has what was reached and, but for `no-command`, the number of commands that are left. Whoever answers is given that number too, so they may answer the same question in another way later.

Three policies are included. `doubling` gives 1, 2, 4 and so on, and stops at a refusal. `halving n` gives n each time and halves it after a page that is too short, which finds a length that someone can give. `insisting n` gives n + 1 whatever happens.

## 3. What is proved

For every equation, fuel, start, number of commands and policy.

| Statement | Name in `CA33O.Right` |
| --- | --- |
| Whoever answers: no length that passed is 0. The pages that passed, the refusals and the commands left are the commands at the start. The rows, the next number and both flags are those of one page as long as the passed lengths together. And the reason for the end is right | `accounts` |
| Without its refusals the transcript is that of CA32O's `along` with right pages, for the list of the passed lengths | `realises` |
| After a page that passes, the next number is larger | `gets-further` |
| No more pages pass than rows were left | `few-pass` |
| With right answers, a policy that gives no 0 after a page that passed, and as many commands as rows are left: all rows come, and nothing is refused | `gets-all` |
| If the policy never gives 0 and every page is refused, all commands are used, no row is given out, and the state is as before | `for-ever` |
| At `none-ever` all solutions from the start on were given out, and no larger fuel has another | `none-ever-is` |
| A new sequence begins right, whoever answers | `from-the-start` |

**Not proved:** time and live data. That `halving` finds a fitting length is shown in small cases and by comparison only.

## 4. Small cases

The equation is x + 2 y = 4 with x up to 4 and y up to 2. It has three answers from fuel 5 on, and the search ends at 6. All that is expected is written by hand in `Controls`.

| Case | What is seen |
| --- | --- |
| `doubling` | one row, then two, the end of the rows, and 7 of 9 commands left (`twice-as-many`) |
| One command, and none | the end `no-command` with the length that was wanted (`too-few`) |
| A policy that has enough after one row | it stops with 8 commands left (`zero-stops`) |
| Someone who gives one row at most, and lengths from 4 on | 4 and 2 are refused as too short, and then 1 passes three times (`finds-out`) |
| The last page is short | it passes (`short-last`) |
| The second page says that nothing follows, and the policy insists | three refusals, no command left, and the first row stays (`for-ever`) |
| The same, but only once, or with another length asked for | all rows come (`told-once`, `asks-for-two`). `doubling` stops there (`gives-up`) |
| The first page is wrong | nothing begins (`no-start`) |
| Fuel 5 and fuel 6 | the same rows, `none-yet` and `none-ever`. With 6 the search has ended even when rows are left (`two-things`) |
| Fuel 3 and fuel 5 | at 3 no further row is there, and at 5 two more are (`more-later`) |

**Checks that must fail,** each with an accepted twin in the same file: `ZeroGrant`, a policy that stops, as one that comes to the last row. `AlteredFlag`, the page that denies the rows behind it, as one that passes. `EndOfRows`, the last row under a cut search as the end of the search.

## 5. The compiled client

`run.py check` compares the client with a model that tries all pairs within the bounds and has its own policies. No proof is compiled in.

- **74,040 readers for 3,702 questions** print what is expected, with four policies. The pages are right, or one is wrong always or for a while, or none has more than a few rows.
- **The list.** CA32O's client gets the passed lengths of each as a list, and gives the same rows and state each time. With both ways of printing here that makes 222,120 requests.
- **Refusals.** All seven reasons occur, 20,366 times in all. The rows given out were right in all. In 367 readers another length passed after a short page, and in 1,507 two or more commands were all refused.
- **Ends.** 14,046 readers gave all rows of a cut search, 7,005 all rows of one that had ended, and 4,595 stopped with rows left although the search had ended.

**Pages and rows, as GHC counts them,** with 199 rows left. Each page needs one more look, to see whether a row is behind it, and so does the page of length 0 at the start.

| Policy and pages | Commands | Passed | Refused | Rows given out | Rows checked |
| --- | ---: | ---: | ---: | ---: | ---: |
| `doubling`, right | 0 | 0 | 0 | 0 | 1 |
| `doubling`, right | 300 | 8 | 0 | 199 | 208 |
| always 10, right | 300 | 20 | 0 | 199 | 220 |
| always 1, right | 100 | 100 | 0 | 100 | 201 |
| always 10, a wrong flag at the first page | 50 | 0 | 50 | 0 | 551 |
| the same for the first ten commands, then right | 50 | 20 | 10 | 199 | 330 |
| `doubling`, a wrong flag at the first page | 50 | 0 | 1 | 0 | 3 |

**So the commands limit the pages, and not the work.** A refused page may be checked to its end, and be refused only for its flag. Whoever insists on long pages can check commands × length rows and get none.

**Time and memory,** for one long equation. GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 7 ms (4 to 10). No run was stopped by a limit. The client also makes the pages, which is part of all times. All samples are in [`agda/ca33o/recorded/`](../../agda/ca33o/recorded).

| Lengths | Reader | Passed, refused | Rows | Median ms (range) | Allocated MB | Most live MB |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| always 1 | here | 20,000, 0 | 20,000 | 28.9 (26.9 to 39.0) | 73 | 1.2 |
|  | CA32O, a list | 20,000, 0 | 20,000 | 36.1 (28.3 to 51.5) | 77 | 1.2 |
| always 10 | here | 2,000, 0 | 20,000 | 13.3 (11.9 to 17.7) | 22 | 0.2 |
|  | CA32O, a list | 2,000, 0 | 20,000 | 13.8 (12.9 to 18.2) | 23 | 0.2 |
| 1, 2, 4 and so on | here | 14, 0 | 16,383 | 12.8 (11.8 to 16.6) | 14 | 1.1 |
|  | CA32O, a list | 14, 0 | 16,383 | 11.9 (9.9 to 13.9) | 14 | 0.8 |
| 8,000, halved until pages of at most 100 pass | here | 323, 7 | 20,026 | 10.9 (9.2 to 15.4) | 18 | 0.1 |
|  | CA32O, a list | 323, 0 | 20,026 | 11.6 (9.3 to 12.2) | 18 | 0.1 |
| always 10, all refused | here | 0, 2,000 | 0 | 17.1 (13.2 to 22.6) | 38 | 0.3 |

The ranges overlap in each pair, so no difference in time between the two readers is shown. CA32O's client also reads its list from the input. "Most live" is from a separate run in which the collector works very often.

## 6. Limits

- One equation in two unknowns, as in CA29O to CA32O, and one fuel in each sequence. A new fuel needs a new sequence.
- A policy sees the last reply only, and not the ones before or the commands that are left.
- The commands limit how many pages are asked for. They don't limit how long a policy itself computes, or how much of a refused page is checked.

## 7. Recommendation

1. Use `run` where the length should follow what comes back, and CA32O's `along` where the list is known.
2. Give as many commands as rows are expected, and some for refusals. Let the policy stop, or ask for less, after a refusal.
3. Say "nothing more under this fuel" at `none-yet`, and "nothing more" only at `none-ever`.
4. Nothing in Saved or in the command changes, and no adoption is proposed.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca33o/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 5a3df3da925f27308e7ec899c02aec2e32423e3e`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca33o/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=5a3df3da925f27308e7ec899c02aec2e32423e3e agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request. It was not run here.
