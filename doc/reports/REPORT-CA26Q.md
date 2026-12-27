# Report: step CA26Q (one credit for many searches, with a reservation for each)

26 December 2026 · Claude for Timothy Barbour · Brief CA26Q in `doc/TASK-AGDA-CA26.md` (#975) · Trace [`doc/trace/CA26Q.md`](../trace/CA26Q.md) · Base `d4b040b4e08da41f331411834f5893cb8300a5ec` · Sources [`agda/clients/CA26Q/`](../../agda/clients/CA26Q), [`agda/test/refused/CA26Q/`](../../agda/test/refused/CA26Q), [`agda/ca26q/`](../../agda/ca26q)

## 1. Answer

**An accepted move reserves its credit.** So does an opened text. Just what the replay will need is set aside for that search, and no other search can spend it. What can't be set aside is declined or not opened.

**With that, a promise is kept.** A search that is replaying comes to its verdict by one call that is large enough, whatever the others did meanwhile. No search is ever out of credit. Both are proved for every caller.

**Without it, the guard promises little.** It sees that the shared credit covers a move, and then another search spends that credit. The small example below loses its page and its text that way.

**The parts fit together unchanged.** Each search is served by CA25J's client, so a replay keeps no answer. The common account is as in CA25I. Open searches and commands have bounds of their own.

## 2. What is reserved

Nothing is stored for the reservation. It is always what is still missing, which the state of a search says already:

| State of the search | Set aside |
| --- | --- |
| Replaying, with m transitions missing | m |
| Ready, or refused | 0 |

For an event, a search gets the free credit and its own part. Afterwards its part is set aside again.

- **Opening** a text with the number T needs T free. Otherwise the reply is `unfunded`, with both numbers. The text was right, and nothing is said against its number.
- **A move** of a ready search at the number T needs T free. During a replay its own part counts too.
- **Work** is paid from the part, and never needs free credit.
- **What is left over goes back** when the search is closed or refused, or moves again.

## 3. One search spends another's credit

The search has nine transitions. The credit is 8, and the number of the first text is 3, of the second 5 (`Controls.weaker` and `stronger`, for all four pairs of stores).

| Command | Shared credit | Charged | Reserved credit | Charged |
| --- | --- | ---: | --- | ---: |
| Open the first, and work | there | 3 | there | 3 |
| Move the first | suspended, 3 missing | 0 | the same, and 3 of 5 are set aside | 0 |
| Open the second | opened | 0 | `unfunded`: needs 5, 2 are free | 0 |
| Work on the second | there | 5 | nobody | 0 |
| Work on the first | out of credit | 0 | there | 3 |
| Page and text of the first | none | | the page, and the text with the number 8 | |

If the second is opened before the move, the move is declined, and both searches have their pages.

**What the reservation costs.** Credit that is set aside for a search that never works can't be used by others. In `Controls.idle` a second text isn't opened though nothing was spent, and with the shared credit it is. A caller gets it back by closing the first.

## 4. What is proved

For every client of `Saved.Opening`, all limits, and every caller, that is every program that chooses its commands by what it sees.

| Statement | Name in `CA26Q.Right` |
| --- | --- |
| All replays, what is set aside and what is free are the credit given. The symbols read and those left are the input. The open searches and the free slots are the slots | `accounts` |
| So none is ever exceeded, not even by replays and reservations together | `never-more` |
| With m commands, at most m + 1 lines are shown, the last one saying that there are no more | `few-lines` |
| At any desk, no event is answered with `out-of-credit` | `never-out` |
| At any desk, one call for what is missing gets `there` or `no-such-number` from a replaying search | `will-decide` |
| Commands about others leave a search just as it is; so the promise holds after any of them | `untouched`, `kept-for-it` |
| One event is served as by CA25J's client with the free credit and the search's part | `as-alone` |
| A page is what the search that never stopped has there, and only follows a number in range | `pages-right` |
| With a slot, and a limit that the input covers, a text is refused just as by Saved | `as-saved` |

`will-decide` needs no history and no invariant, because the reservation is no second number that could be wrong.

## 5. Slots and commands

- **Slots** bound the searches that are open at a time. Without a free slot a text isn't looked at, and costs no input. A closed search leaves its slot, but not its name. So an old name never means another search. CA25I used places as names, and never used one again.
- **Commands** are counted whatever they do. This closes a gap that the review of CA25 names: without input, attempts to open cost nothing and can be made for ever. After the last one the desk says `out-of-commands` once and stops. A caller that wants a text to store must ask before.

## 6. Checks that must fail

Each has an accepted twin in the same file.

- `SharedPromise`: the shared credit, offered with the promise of the reservation. Alone, the same search comes back.
- `NameAgain`: the name of a closed search, used for the one that has its slot now.

## 7. The compiled client

`run.py check` uses the coin queries of Saved. No proof is compiled in.

- **Callers.** 24,664 runs of 2,000 random callers print what a second model expects, with both policies, all pairs of stores, and limits that suffice or don't. Every verdict and every reason of a refusal occurs. The policies differ for 1,228 inputs.
- **Promises.** At the end one call was added for each search that was still replaying. With the reservation all 8,573 came to a verdict, 33 times with nothing free. With the shared credit 689 didn't.

**Transitions as GHC counts them,** by the entries of both walks and both stores' searches. The same for all pairs of stores. The search has 126 transitions.

| What is done | Credit | Policy | Charged | New, for pages | Counted by GHC | The first search ends with |
| --- | ---: | --- | ---: | ---: | ---: | --- |
| Number 40 moves, then 60 is opened | 100 | reserving | 80 | 31 | 111 | its page |
| | | sharing | 100 | 0 | 100 | out of credit |
| 60 is opened, then 40 moves | 100 | reserving | 100 | 31 | 131 | its page |
| | | sharing | 100 | 0 | 100 | out of credit |
| One past the end, opened five times | 259 | both | 252 | 0 | 252 | |
| Number 40, ten times, left after 9 | 100 | both | 63 | 0 | 63 | |

In the last row only seven are opened: then 37 are free, and each needs 40.

**Time.** GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else running, one process for each run, whose start takes 4 ms (3 to 5). "Most live" is from a separate run in which every collection sees all live data. This is for lists. The rest, and all samples, are in [`agda/ca26q/recorded/`](../../agda/ca26q/recorded).

| What is done | Desk | Median ms (range) | Allocated MB | Most live MB | Charged |
| --- | --- | ---: | ---: | ---: | ---: |
| One opening, number 56,811 | CA25I | 312 (263 to 335) | 588 | 0.5 | 56,811 |
| | sharing | 310 (244 to 320) | 578 | 0.5 | 56,811 |
| | reserving | 309 (253 to 348) | 578 | 0.5 | 56,811 |
| Ten, each closed | CA25I | 2,778 (2,546 to 2,981) | 5,879 | 0.5 | 568,110 |
| | sharing | 2,890 (2,494 to 3,787) | 5,779 | 0.5 | 568,110 |
| | reserving | 3,007 (2,643 to 3,119) | 5,779 | 0.5 | 568,110 |
| Ten, all kept | CA25I | 3,389 (2,963 to 4,388) | 5,880 | 4.0 | 568,110 |
| | sharing | 3,275 (2,941 to 3,515) | 5,780 | 4.0 | 568,110 |
| | reserving | 3,302 (2,858 to 3,471) | 5,780 | 4.0 | 568,110 |
| Number 213,526, many answers passed | CA25I | 1,348 (1,214 to 1,381) | 571 | 1.6 | 213,526 |
| | sharing | 1,289 (1,064 to 1,471) | 534 | 0.35 | 213,526 |
| | reserving | 1,243 (1,177 to 1,318) | 534 | 0.35 | 213,526 |

- **The reservation costs nothing that I can see.** Allocation and live data are the same for both policies, and the ranges of time overlap.
- **The walk saves the answers that are passed.** 1.6 MB become 0.35 in the last load. CA25J has a larger one.
- Searches that are kept open cost memory each, about 0.4 MB here. That is what the slots are for.
- The recorded rows with 5,000 pages, and with 300 openings, compare the drivers and not the desks: CA25I's prints each line from more pieces.

## 8. Limits

- **A reservation can be hoarded.** A caller may open texts and leave them. The slots bound how many, not how much of the credit. All callers here share one owner. Several owners would each need a part of their own.
- **New transitions of pages aren't bounded.** CA26H has an allowance for these. The two aren't combined.
- The input counts symbols. The output, the look-ups in the table (one step for each open search) and the memory of a waiting search aren't bounded, but by slots and commands.
- A desk is a value, and one that is copied could be spent twice. As in CA25I, callers never get it.
- `as-saved` is for a free slot and enough input. Otherwise the reply says which of the two is lacking.
- The timing was made just before CA25T landed, on the same sources. The checks were run again on the base.
- Finite trees and steps of one. The proofs are about the Agda functions. That the compiled client does just this work is a test.

## 9. Recommendation

1. If several saved searches ever share a credit, reserve. A guard over a shared credit tells a caller "covered", and that can be untrue one command later.
2. Give a service all four limits: credit, input, slots and commands. Each closes a gap that the others leave.
3. Nothing of Saved needs to change for now.

## 10. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca26q/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base d4b040b4e08da41f331411834f5893cb8300a5ec`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca26q/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=d4b040b4e08da41f331411834f5893cb8300a5ec agda/scripts/check.sh`

The last runs all eight parts, and CI runs the same parts on every head of the pull request.
