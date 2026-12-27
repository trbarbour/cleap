# Report: step CA25I (one budget for all openings of saved searches)

26 December 2026 · Claude for Timothy Barbour · Brief CA25I in `doc/TASK-AGDA-CA25.md` (#927) · Trace [`doc/trace/CA25I.md`](../trace/CA25I.md) · Base `a5558f9c4fc1f028983c2952829f9404ea8a0f84` · Sources [`agda/clients/CA25I/`](../../agda/clients/CA25I), [`agda/test/refused/CA25I/`](../../agda/test/refused/CA25I), [`agda/ca25i/`](../../agda/ca25i)

## 1. Answer

**One credit can pay for all openings, and then opening a text again gains nothing.** A desk holds the credit. An opened search has none of its own: for each event it borrows what is left, and gives back the rest. So the replays of all openings together cost at most the credit, whether they succeed, are refused or are abandoned.

**A second allowance is needed, for reading.** A text that is refused costs no replay, but somebody read it. The desk counts the symbols read from all texts. That is apart from the limit on the length of one text.

**The bound holds if each desk is used once.** Agda can't enforce that by a type. Here a caller never gets a desk. It gives commands, and one function hands the desk from each command to the next. Whoever keeps a balance and uses it twice spends it twice (section 4).

## 2. What the desk does

| Command | Shown | Transitions charged | Symbols charged |
| --- | --- | --- | --- |
| Open a text | `opened` with its place and number | 0 | Its length |
| | `refused` with Saved's reason | 0 | Its length |
| | `refused too-long`: longer than its own limit | 0 | That limit |
| | `out-of-input`: longer than the input that is left | 0 | What is left |
| Work, page or move at a place | CA23D's verdicts | Those of CA23D | 0 |
| The text to store | The text, or `no-text` before the number is reached | 0 | 0 |
| Close a place | `closed`. The place isn't given to another | 0 | 0 |
| Anything at a place where nothing is open | `nobody` | 0 | 0 |

Closing gives no credit back. `out-of-input` and `out-of-credit` are no verdicts on a text.

## 3. What is proved

For every client of `Saved.Opening`, both allowances, and every caller, also one that chooses its next command by what it has seen.

| Statement | Name in `CA25I.Right` |
| --- | --- |
| All transitions charged and the credit left are the credit given; the same for the symbols and the input | `accounts` |
| So all replays of all openings cost at most the credit, and all texts together at most the input | `never-more` |
| The charges shown beside the verdicts are the ones that are summed | `sums-are` |
| An opening costs no replay, and reads no more than its own limit and the input left | `read-within` |
| If the input left covers the limit of the text, the verdict is Saved's | `as-saved` |
| Each open search stands where its number says, whoever used the credit in between | `sound-after` |
| A page is the one that the search on the list has after so many transitions, and only a number in range gets one | `page-right` |
| A refused number is larger than the search | `refusal` |
| Taking the table of searches apart at a place, and going back with another entry, is putting that entry there | `finds` |
| An event at one place leaves the others as they were, and an opening leaves them all | `others-kept`, `opening-keeps` |

These are statements about the Agda functions. The charges are the numbers that CA23D's client reports. That the compiled program does just this work is a test (section 6).

## 4. The hypothesis: one use of each desk

The sum in `accounts` runs over a sequence, in which each command gets the desk that the one before it left. `serve` makes sure of that for whoever writes a `Caller`.

A desk is an ordinary value, though. A program that holds one can serve two commands with the same. `Controls.spent-twice` does so: 4 transitions of credit pay for 8. No theorem is wrong there, since none speaks of two futures of one desk.

So a service has to keep the desk in one place, and change it in one step for each command. Two threads or two processes that each read the balance, work, and write it back would spend it twice. The text to store holds no balance, and must not: a text can be copied by anyone.

## 5. Small cases

Agda computes these, with everything seen written by hand (`CA25I.Controls`). The search has nine transitions.

**A number past the end, opened three times, with a credit of 12.**

| Opening | One credit | Charge | The credit anew for each | Charge |
| --- | --- | ---: | --- | ---: |
| First | no such number | 9 | no such number | 9 |
| Second | out of credit, 7 missing | 3 | no such number | 9 |
| Third | out of credit, 10 missing | 0 | no such number | 9 |
| Together | | 12 | | 27 |

- **Refusals first** (`refusals-first`): an empty text, a malformed one and one of another query cost symbols only. The number 3 after them is in range, and gets its page with a credit of just 3.
- **Two searches side by side** (`side-by-side`): one waits while another is opened, used, closed. The first keeps its place and its page, and both are paid from 11 = 3 + 8.
- **Two limits** (`two-limits`): a text over its own limit, and the same text when the input is used up, get different answers.

**Checks that must fail**, each with an accepted twin in the same file:

- `CreditCopied`: the wrong desk, offered with the bound of the right one. It is the smallest case, with two openings: 18 transitions for a credit of 12.
- `InputPerText`: the length of one text, taken for enough input for two.

## 6. The compiled client

`run.py check` uses the coin queries of Saved. No proof is compiled in.

**Callers.** 9,600 runs of 2,400 random callers print what a second model expects. They open good, repeated, damaged and too long texts, and work, page, move, store and close in any order. All four pairs of stores occur. Credit and input are ample, just enough, or too small. Each verdict, and each reason of Saved but two, occurs in at least 989 runs. The two are other counting and other program, which `saved/run.py` tests. With the credit anew for each opening, 925 of the runs would overspend.

**Transitions as GHC counts them.** The same for all pairs of stores. The search has 126 transitions, and the text of number 40 has 41 symbols.

| What is done | Credit | Charged | New, for pages | Counted by GHC | Symbols charged |
| --- | ---: | ---: | ---: | ---: | ---: |
| Number 127, one past the end, opened five times | 259 | 259 | 0 | 259 | 205 |
| The same, credit anew for each | 259 | 630 | 0 | 630 | 205 |
| Number 40, opened ten times and left after 39 | 100 | 100 | 0 | 100 | 410 |
| The same, credit anew for each | 100 | 390 | 0 | 390 | 410 |
| Ten damaged texts, a good one, a page | 40 | 40 | 31 | 71 | 451 |
| One kept, another opened, left and closed, a page of the first | 79 | 79 | 31 | 110 | 82 |
| Four texts, input for two and a half | 80 | 80 | 0 | 80 | 102 |
| A text of 3,000 symbols with the limit 90, five times | 80 | 0 | 0 | 0 | 450 |

GHC's count of the calls of the length check is as expected too. For a text that isn't too long it is twice the length and two more, because Saved's `admit` checks again what the desk has checked. For a text that is too long it is the symbols charged and one more. The charge is the length and not the whole work of reading, which takes a few passes over the text.

**A trap for whoever keeps sessions in a table.** My first desk looked a session up, let it work, and then put the new one in its place. The results and the counts were right, but one replay had 165 MB of live data and took 842 ms instead of 318. While the search works, the old table was still needed for the update, and in it the old session, which holds the beginning of the search and so everything made of it. Now the desk takes the table apart first (`Desk.look-up`), and only the other places wait. `Right.finds` proves that this is the same as looking up and putting back. Neither a proof of results nor a count of transitions finds such a fault. Only the live data showed it.

**Time.** The number is 56,811 and its text has 48 symbols. The credit is given in multiples of the number. GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else running, one process for each run. "Most live" is from a separate run in which every collection sees all live data.

| What is done | Credit | Store | Median ms (range) | Allocated MB | Most live MB | Charged |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| Nothing: the start of the process | 0 | | 5 (3 to 5) | 0.1 | 0.1 | 0 |
| One opening | 1 | lists | 318 (255 to 473) | 588 | 0.5 | 56,811 |
| Ten openings, each closed | 10 | lists | 2,946 (2,423 to 3,429) | 5,879 | 0.5 | 568,110 |
| Ten openings, all kept | 10 | lists | 3,461 (2,859 to 3,773) | 5,880 | 4.0 | 568,110 |
| Ten openings, each closed | 2 | lists | 623 (597 to 686) | 1,177 | 0.5 | 113,622 |
| The same, credit anew for each | 2 | lists | 3,046 (2,725 to 4,071) | 5,879 | 0.5 | 568,110 |
| One opening | 1 | compressed | 203 (159 to 282) | 622 | 0.7 | 56,811 |
| Ten openings, each closed | 10 | compressed | 1,789 (1,594 to 2,029) | 6,222 | 0.7 | 568,110 |
| Ten openings, all kept | 10 | compressed | 2,524 (2,207 to 3,099) | 6,222 | 6.3 | 568,110 |
| Ten openings, each closed | 2 | compressed | 442 (304 to 565) | 1,245 | 0.7 | 113,622 |
| The same, credit anew for each | 2 | compressed | 1,742 (1,637 to 1,872) | 6,222 | 0.7 | 568,110 |
| 5,000 damaged texts | 1 | | 230 (189 to 289) | 1,742 | 8.0 | 0 |

Allocation is in proportion to the transitions charged, and time roughly so. The damaged texts take 230 ms for 240,000 symbols, the reading of the commands included, and no transition. So without a limit on the input a caller can cause work that the credit never sees. Each open search that is kept needs about half a megabyte here. All samples are in [`agda/ca25i/recorded/`](../../agda/ca25i/recorded).

## 7. Limits

- **The number of openings isn't limited.** With no input left, each further opening looks at one symbol at most, but is still answered.
- **The number of open searches isn't limited**, nor their memory. A closed place keeps an empty entry in the list.
- **Pages are new work** and cost no credit, as in CA23D. A caller limits them by the request. A service that wants to limit all work needs a third sum.
- **One caller can use up the credit of the others**, if several share a desk. A desk for each user is the simple remedy.
- A ready search can lose its place by a move that the credit doesn't cover. CA24A's guard would go in front of the event, as it does there.
- Transitions and symbols, not time or memory. Finite trees and steps of one.

## 8. Recommendation

1. A service that lets others open texts should keep one desk for each user, in one place.
2. It should set both allowances. The number in a text is known when it is opened, so a caller can see at once whether the credit covers it.
3. No change to the format, to Saved or to the shared session follows from this step. Whether a public interface should have such a desk is Tim's decision, and I don't propose it now.

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca25i/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base a5558f9c4fc1f028983c2952829f9404ea8a0f84`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca25i/run.py check'`, and `measure DIRECTORY` (5 minutes)
- `CLEAP_AGDA_BASE=a5558f9c4fc1f028983c2952829f9404ea8a0f84 agda/scripts/check.sh`

The last runs all eight parts, and CI runs the same parts on every head of the pull request.
