# Report: step CA34O (a policy of next lengths with budgets of commands, rows and refusals)

29 December 2026 · Claude for Timothy Barbour · Brief CA34O in `doc/TASK-AGDA-CA34.md` (#1439) · Trace [`doc/trace/CA34O.md`](../trace/CA34O.md) · Base `792233c37b65f754441c27bf58c994f6867b4e09` · Sources [`agda/clients/CA34O/`](../../agda/clients/CA34O), [`agda/test/refused/CA34O/`](../../agda/test/refused/CA34O), [`agda/ca34o/`](../../agda/ca34o)

## 1. Answer

**CA33O's policies can run on an explicit budget, and none of its parts pays for another.** CA33O counted commands only. Now there are three numbers: commands, rows and refusals. The policy sees what is left of each, and the last checked reply.

- A page that passes takes one command and its length in rows.
- A page that is refused takes one command and one refusal. It takes no row.

**Whoever answers, what was used and what is left add up to each budget.** So the grants together are never more than the rows, and at most as many pages are refused as there are refusals.

**After every step the rows given out are the first ones of the fixed-fuel answers,** as many as were granted, or all if there are fewer. A refusal takes nothing back.

**A length that is too large is cut to the rows that are left.** The policy need not calculate.

**The rows that are checked in vain have a bound of their own:** refusals × rows. They aren't part of the budget of rows. In CA33O only the number of commands limited them.

**Outside the budgets** are the policy's own time, and the time of whoever answers. The policy is asked once for each command used, and at most once more.

## 2. How it works

`run` keeps CA33O's state. In each step it looks at these in order, and ends at the first that fails.

| Looked at | End | What the end tells |
| --- | --- | --- |
| Is a further row there? | `no-more-rows` | what is left of each budget. The policy isn't asked |
| Does the policy give a positive length? | `no-grant` | the budgets and the last reply |
| Is a command left? | `no-command` | the same, and the length that was wanted |
| Is a refusal left? | `no-refusal` | the same |
| Is a row left? | `no-row` | the same |

Then the length is cut to the rows that are left, and the page is asked for and checked by CA29O's `verdict`.

**One refusal must be left before a page is asked for,** since the page may be wrong. So a budget without refusals gives no page, and someone who is always right still needs one, which stays unspent.

`blind` makes any policy of CA33O one that doesn't look at the budgets. New are `all-at-once`, which asks for all rows that are left, and `careful`, which stops when only one refusal is left.

## 3. What is proved

For every equation, fuel, start, budget and policy.

| Statement | Name in `CA34O.Right` |
| --- | --- |
| Whoever answers: no grant is 0. Passed pages, refused pages and commands left are the commands at the start. Grants and rows left are the rows. Refused pages and refusals left are the refusals. The refused pages asked for no more than refusals × rows. The rows, the next number and both flags are those of one page as long as the grants together. And the reason for the end is right | `accounts` |
| The same for the rows after each step, whether its page passed or not | `each-prefix` |
| What was given out by any step is there at the end | `stays` |
| From the start: the rows given out are the first ones of the answers under this fuel, as many as the grants together | `agrees`, `from-the-start` |
| Without its refusals the transcript is that of CA32O's `along`, for the list of the grants as they were cut | `realises` |
| With right answers, a policy that gives no 0 after a page that passed, as many commands as rows, and one refusal: nothing is refused, and all rows come or the budget of rows is used up | `all-or-spent` |
| If the policy never gives 0 and every page is refused, the refusals are the smaller of the commands and the refusals at the start. No row is given out or spent, and the state is as before | `for-ever` |
| A policy that doesn't look at the budgets and gives at most G: with commands × G rows, and as many refusals as commands, the transcript is CA33O's | `as-before` |
| At `none-ever` all solutions from the start on were given out, and no larger fuel has another | `none-ever-is` |

**Not proved:** time and live data, and how often the policy is asked. The last is read from the definition and counted by GHC (section 5).

## 4. Small cases

The equation is x + 2 y = 4 with x up to 4 and y up to 2. It has three answers from fuel 5 on, and the search ends at 6. All that is expected is written by hand in `Controls`. Budgets are written commands, rows, refusals.

| Case | What is seen |
| --- | --- |
| No commands, no rows, or no refusals | nothing is asked for, and each has its own end (`no-commands`, `no-rows`, `no-refusals`) |
| Nothing at all, at the last row | the end of the rows, and not a lack of commands (`at-the-last`) |
| Two rows each time, with 3 rows | the second grant is cut to 1, and all rows come (`is-cut`) |
| 99 rows each time, with 2 rows | two come, and the end says that 99 were wanted (`one-left`) |
| 8 rows at once, and only three are there | the page passes, and 8 are spent (`short-last`) |
| Every page after the first denies that rows follow; 9, 9, 3 | three refusals. The first row stays, and 5 commands and 8 rows are left (`again-and-again`) |
| The same with 3 commands | those end it, and one refusal is left (`or-by-commands`) |
| The same only once; 4, 3, 2 | all three rows come, with a budget for just three (`told-once`). With one refusal it ends after the lie (`one-is-too-few`) |
| CA33O's `halving` from 4 on, and pages of one row at most | two refusals, then three pages (`finds-out`) |
| `careful` | it stops by itself with one refusal left (`keeps-one`) |
| Just enough rows, with fuel 5 and fuel 6 | `none-yet` and `none-ever` (`two-things`). With one row less, rows are left in both (`one-row-less`) |
| Fuel 3 and fuel 5 | at 3 no further row is there, and at 5 two more are (`more-later`) |

**Checks that must fail,** each with an accepted twin in the same file: `RefusalSpent`, all rows after a lie, with two refusals and with one. `GrantTooLarge`, a grant of two rows that isn't cut, with a budget for two and for one. `SearchOver`, the last row as the end of the search, with fuel 6 and with 5.

## 5. The compiled client

`run.py check` compares the client with a model that tries all pairs within the bounds and has its own budgets. No proof is compiled in.

- **225,822 readers for 3,702 questions** print what is expected, with seven policies. The pages are right, or one is wrong always or for a while, or none has more than a few rows. The model also adds up each budget.
- **CA33O.** With enough rows and refusals, CA33O's client prints the same steps for 44,424 of them. With both ways of printing here that makes 496,068 requests.
- **Ends.** 141,393 readers came to the last row, 30,932 lacked commands, 23,018 refusals and 15,160 rows, and in 15,319 the policy stopped.
- **Refusals.** All seven reasons occur, 34,400 times in all. The rows given out were the first ones in all. In 2,538 readers the refusals were used up with commands and rows left.

**Pages, rows and questions, as GHC counts them,** with 199 rows there. Each page needs one more look, to see whether a row is behind it, and so does the page of length 0 at the start.

| Policy and pages | Commands, rows, refusals | Passed | Refused | Rows given out | Rows checked | Policy asked |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| always 10, right | 0, 1,000, 9 | 0 | 0 | 0 | 1 | 1 |
| always 10, right | 300, 1,000, 1 | 20 | 0 | 199 | 220 | 20 |
| always 10, right | 300, 95, 1 | 10 | 0 | 95 | 106 | 11 |
| always 10, a wrong flag at the first page | 50, 1,000, 50 | 0 | 50 | 0 | 551 | 51 |
| the same | 50, 1,000, 3 | 0 | 3 | 0 | 34 | 4 |
| the same | 50, 5, 3 | 0 | 3 | 0 | 19 | 4 |
| all at once, right | 9, 50, 1 | 1 | 0 | 50 | 52 | 2 |
| 1 after 1,000 steps of its own, right | 300, 10, 1 | 10 | 0 | 10 | 21 | 11 |

**The last policy made 11,011 steps of its own for 10 rows.** No budget sees them.

**Time and memory,** for one long equation. GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 5 ms (4 to 5). No run was stopped by a limit. The client also makes the pages, which is part of all times. All samples are in [`agda/ca34o/recorded/`](../../agda/ca34o/recorded).

| Lengths | Reader | Passed, refused | Rows | Median ms (range) | Allocated MB | Most live MB |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| always 1 | here | 20,000, 0 | 20,000 | 37.2 (35.1 to 49.4) | 77 | 1.2 |
|  | CA33O | 20,000, 0 | 20,000 | 36.0 (34.3 to 49.6) | 73 | 1.2 |
| always 10 | here | 2,000, 0 | 20,000 | 14.4 (13.5 to 18.5) | 23 | 0.2 |
|  | CA33O | 2,000, 0 | 20,000 | 13.9 (13.0 to 14.6) | 22 | 0.2 |
| 8,000, halved until pages of at most 100 pass | here | 323, 7 | 20,026 | 12.4 (11.5 to 13.5) | 18 | 0.1 |
|  | CA33O | 323, 7 | 20,026 | 12.2 (11.6 to 12.9) | 18 | 0.1 |
| always 10, all refused | here | 0, 2,000 | 0 | 18.3 (16.8 to 19.7) | 39 | 0.3 |
|  | CA33O | 0, 2,000 | 0 | 17.7 (16.6 to 23.1) | 38 | 0.3 |
| the same with 20 refusals | here | 0, 20 | 0 | 4.6 (4.2 to 6.2) | 1 | 0.1 |
| always 1, each after 10,000 steps of the policy | here | 2,000, 0 | 2,000 | 113.9 (112.9 to 147.3) | 328 | 0.2 |

The ranges overlap in each pair, so no difference in time is shown. The two new budgets allocate up to 6% more. "Most live" is from a separate run in which the collector works very often and each collection is complete.

## 6. Limits

- One equation in two unknowns, as in CA29O to CA33O, and one fuel in each sequence.
- The policy is a function. Its time isn't bounded by any budget, and neither is the time of whoever answers.
- The rows checked in refused pages are bounded by the product of refusals and rows. Each check also looks for one row more, and so does the page of length 0 at the start.
- A last page that is short spends its whole grant. This changes only what the end says is left.

## 7. Recommendation

1. Use `run` where an unreliable party answers, or where the total number of rows must be limited, and CA33O's reader where commands are enough.
2. Give as many commands as rows and refusals together, if the policy may ask for single rows.
3. Give one refusal more than you want to bear, since the last must be left before a page is asked for.
4. Nothing in Saved or in the command changes, and no adoption is proposed.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca34o/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 792233c37b65f754441c27bf58c994f6867b4e09`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca34o/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=792233c37b65f754441c27bf58c994f6867b4e09 agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request. It was not run here.
