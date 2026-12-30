# Report: step CA35O (a limit on the work of checking refused pages)

30 December 2026 · Claude for Timothy Barbour · Brief CA35O in `doc/TASK-AGDA-CA35.md` (#1507) · Trace [`doc/trace/CA35O.md`](../trace/CA35O.md) · Base `7e6261fac493e606c37f0c6597398a549b8a5fa4` · Sources [`agda/clients/CA35O/`](../../agda/clients/CA35O), [`agda/test/refused/CA35O/`](../../agda/test/refused/CA35O), [`agda/ca35o/`](../../agda/ca35o)

## 1. Answer

**CA34O's reader now has a fourth limit, on the work of checking pages that are refused.** A unit of work is one look: at the next place of a page's list of rows, or at the row that would come behind the page. Each unit is taken before the look.

**A right page of n rows has n + 2 looks:** its rows, the end of the list, and the look-ahead. No page has more than its grant and 2, however long it is. A page with a wrong final flag costs as much as the right one.

**A page that passes gets its payment back.** So only refused pages use up the limit, and right ones don't pay for wrong ones.

**If the work runs out in the middle of a page, the reader ends, and nothing is taken back.** The rows given out are still the first ones of the fixed-fuel answers. None of the unfinished page's rows is given out. Its command is used. The rows and the refusals that were left are still there.

**Refusals × (rows + 2) units are always enough.** Then the transcript is CA34O's. With right answers, rows + 2 are enough, and none is used up.

**Outside all limits** are the steps of the policy and the work of whoever answers (section 6).

## 2. How it works

| Part | What it does |
| --- | --- |
| `Meter.metered` | CA29O's `verdict` with a limit. It says the verdict and what is left, or `ran-out` |
| `Meter.cost` | the looks that a page needs |
| `Metered.run` | CA34O's `run` with the limit W. A refused page leaves less, a page that passes leaves W as it was |

The question, the next number and the status are compared without rows, and are free. After a wrong row the rest of the list is followed only for its length, at the same price, since "too long" comes before "wrong row" in `verdict`.

Two ends are new. `no-work`: the policy would go on, no work is left, and nobody is asked. `unfinished`: the page came, and its check needs more than the looks that were left. The page of length 0 at the start is checked with the same limit and needs 2, so with less the reader says `not-checked`.

`affordable` changes any policy so that it asks for no more rows than can be checked with the work that is left.

## 3. What is proved

**One page**, for every question, page and limit (`CA35O.Cost`):

| Statement | Name |
| --- | --- |
| With the cost and e units more, it is `verdict`, with the same reason, and e units are left | `with-enough` |
| With less than the cost it is `ran-out` | `with-less` |
| The cost is at most the grant and 2 | `at-most` |
| A page that passes costs its rows and 2. With the other final flag it is refused for that, at the same cost | `right-costs`, `flag-costs` |
| With w units, and w rows or more, it is `ran-out` whatever is behind these w rows | `unseen` |

**The reader**, for every equation, fuel, start, budget and policy (`CA35O.Right`):

| Statement | Name |
| --- | --- |
| Whoever answers: passed pages, refused pages, an unfinished one, and commands left are the commands at the start. Grants and rows left are the rows. Refused pages and refusals left are the refusals. Looks in vain and work left are the work. The rows, the next number and both flags are those of one page as long as the grants together. And the reason for the end is right | `accounts` |
| The same rows after each step, and what was given out stays | `each-prefix`, `stays` |
| From the start: the rows given out are the first ones of the answers under this fuel | `agrees`, `from-the-start` |
| If no page is left unfinished, the looks in vain are at most the rows that refused pages were asked for, and 2 for each | `few-looks` |
| **Where work ends it, CA34O's reader can go on** with that state, those budgets and that last reply. It gives the rest of what it gives in one go. The unfinished page is asked for again, with its command given back | `goes-on` |
| With refusals × (rows + 2) units work never ends it, for any policy. So for a policy that doesn't look at the work it is CA34O's reader | `enough`, `as-before` |
| With right answers, a policy that gives no 0 after a page that passed, as many commands as rows, one refusal, and rows + 2 units: nothing is refused, no work is used up, and all rows come or the budget of rows is used up | `all-or-spent` |
| An `affordable` policy never leaves a page unfinished | `no-halves` |
| At `none-ever` all solutions from the start on were given out, and no larger fuel has another | `none-ever-is` |

**Not proved:** time and live data, and that a compiled program asks for no row before it is paid for. `unseen` says that the result doesn't depend on such rows. GHC's counts show that they aren't made (section 5).

## 4. Small cases

The equation is x + 2 y = 4 with x up to 4 and y up to 2. It has three answers from fuel 5 on. All that is expected is written by hand in `Controls`.

| Case | What is seen |
| --- | --- |
| One right row, with 0, 1, 2 and 3 units | it passes only with 3 (`unit-by-unit`) |
| No work, or 1 unit | not even the start is known (`no-work-at-all`). With 2 the first page is unfinished, and rows and refusals are untouched (`two-units`) |
| Single rows, all right, with 3 units | all three rows come, and 3 units are left (`three-units`) |
| A right last page of three rows for a grant of 8 | with 5 units it passes (`short-last`). With 4 it is unfinished and gives no row (`short-last-unfinished`). An `affordable` policy gets all rows with 4 (`by-two`) |
| Wrong final flags, one after the other, 9 units | three refusals at 3 each, and then no work. The first row stays, with 5 commands, 8 rows and 6 refusals left (`again-and-again`) |
| The same with 8 | two refusals, and the third page is unfinished (`in-the-middle`). CA34O's reader goes on from there (`from-there`) |
| A wrong flag only once | 6 units are enough for all rows (`told-once`), and 5 aren't (`told-once-too-few`) |
| One row asked for, and any longer list | too long after 2 looks (`overlong`), also if the first row is wrong (`overlong-and-wrong`). With 1 it isn't known (`overlong-unseen`) |
| A wrong row, a wrong status, another question | no look-ahead in the first two, and no look at all in the last (`wrong-early`) |
| Two refusals and one row, always refused | with 2 × 3 = 6 units the refusals end it, with 5 the work (`six-or-five`) |

**Checks that must fail,** each with an accepted twin in the same file: `HalfPage`, the rows of the unfinished last page as given out. `FreeLookAhead`, a right row with 2 units. `ThirdRefusal`, three wrong flags with 8 units.

## 5. The compiled client

`run.py check` compares the client with a model that tries all pairs within the bounds, and reads a page's cost from its length and the verdict. No proof is compiled in.

- **59,232 readers for 1,234 questions** print what is expected, in 161,654 requests, with eight policies. The pages are right, or one is wrong always or for a while, or none has more than a few rows.
- **Ends.** 34,735 came to the last row. Work ended 3,045 readers: 375 before a page and 2,670 in the middle of one. In 650 of these the page would have been right. 9,872 weren't checked at the start.
- **CA34O.** From where work ended it, CA34O's reader goes on to the transcript that CA34O's own model gives.
- **Refusals.** All seven reasons occur, 12,371 times in all.

**Looks and rows, as GHC counts them,** with 199 rows there, always 10 rows asked for, 50 commands, 1,000 rows and 50 refusals. The page of length 0 at the start adds one place and one row. If the work runs out in the list, one place is come to and not looked at.

| Pages | Work | Passed | Refused | Looks in vain | Places come to | Rows checked | Rows made too many |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| right | 12 | 20 | 0 | 0 | 220 | 220 | 0 |
| right | 11 | 0 | 0 | 11 | 12 | 11 | 0 |
| a wrong flag at the first page | 100 | 0 | 8 | 100 | 94 | 93 | 0 |
| the same | 600 | 0 | 50 | 600 | 551 | 551 | 0 |
| ten right rows, and a million behind them | 100 | 0 | 9 | 100 | 102 | 92 | 9 |
| the same, with 1 refusal | 100 | 0 | 1 | 11 | 12 | 11 | 1 |

**Of the million rows too many, one is made for each refused page,** and none for the page that isn't finished.

**Time and memory,** for one long equation. GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 3 ms (3 to 3). No run was stopped by a limit. The client also makes the pages, which is part of all times. All samples are in [`agda/ca35o/recorded/`](../../agda/ca35o/recorded).

| Pages asked for | Reader | Passed, refused | Looks in vain | Median ms (range) | Allocated MB | Most live MB |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 20,000 of 1 | here | 20,000, 0 | 0 | 27.8 (27.3 to 28.7) | 82 | 1.2 |
|  | CA34O | 20,000, 0 |  | 27.6 (27.2 to 28.5) | 77 | 1.2 |
| 2,000 of 10 | here | 2,000, 0 | 0 | 10.2 (10.1 to 10.7) | 23 | 0.2 |
|  | CA34O | 2,000, 0 |  | 10.7 (10.4 to 11.0) | 23 | 0.2 |
| 20 of 1,000 | here | 20, 0 | 0 | 7.9 (7.7 to 8.4) | 17 | 0.2 |
|  | CA34O | 20, 0 |  | 8.7 (8.3 to 9.2) | 17 | 0.2 |
| 2,000 of 10, a wrong flag in all | here | 0, 2,000 | 24,000 | 13.0 (12.3 to 13.4) | 39 | 0.3 |
|  | CA34O | 0, 2,000 |  | 13.0 (12.4 to 13.7) | 39 | 0.3 |
| the same with 240 units | here | 0, 20 | 240 | 3.2 (3.1 to 3.2) | 1 | 0.1 |
| 2,000 of 10, each a million rows too long | here | 0, 2,000 | 22,000 | 9.5 (9.0 to 9.7) | 22 | 0.3 |

The ranges overlap in all pairs, so no difference in time is shown. The limit allocates about 6% more in the first pair, and less than 2% in the others. "Most live" is from a separate run in which the collector works very often and each collection is complete.

## 6. The costs of the policy and of the producer

**The policy.** It is asked once for each command that is used, and at most once more. Its own steps have no limit: in CA34O's report a policy took 11,011 steps for ten rows. `affordable` adds one comparison to each question.

**The producer.** Its work is counted in none of the limits. The reader bounds only how many pages it is asked for, how many rows each may have, and how many places of its lists are looked at. If the list is made as it is read, as here, no more than one row too many is made for a page. If it is made before it is sent, all of it is, and the reader can't prevent that. The next number, the flags and the question in a page are the producer's work, too, and the reader asks for them without a unit.

**One look isn't one step of a machine.** It compares numbers, and these are as long as the equation's. The price of a row needs a few sums and products of them.

## 7. Limits

- One equation in two unknowns, as in CA29O to CA34O, and one fuel in each sequence.
- Pages that are refused for another question are free of work. Only commands and refusals bound them.
- The looks at pages that pass aren't in the limit. They are at most the rows granted and 2 for each page.
- A page that isn't finished may have been right. The end says how many looks it had, and not what was seen.

## 8. Recommendation

1. Use this reader where refusals are to be many and cheap, or grants are large. Otherwise CA34O's reader is enough, since refusals × (rows + 2) bounds its checks already.
2. Give at least the largest grant and 2 units, or make the policy `affordable`.
3. Nothing in Saved or in the command changes, and no adoption is proposed.

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca35o/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 7e6261fac493e606c37f0c6597398a549b8a5fa4`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca35o/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=7e6261fac493e606c37f0c6597398a549b8a5fa4 agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request. It was not run here.
