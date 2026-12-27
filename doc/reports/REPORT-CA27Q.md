# Report: step CA27Q (reserved replays, a shared allowance for new work, and the texts at the cap)

27 December 2026 · Claude for Timothy Barbour · Brief CA27Q in `doc/TASK-AGDA-CA27.md` (#1016) · Trace [`doc/trace/CA27Q.md`](../trace/CA27Q.md) · Base `73dbf3ae2cf5d35c39f2c5f4be0ad9861edc186f` · Sources [`agda/clients/CA27Q/`](../../agda/clients/CA27Q), [`agda/test/refused/CA27Q/`](../../agda/test/refused/CA27Q), [`agda/ca27q/`](../../agda/ca27q)

## 1. Answer

**One desk can bound all its work and still never lose a search.** It serves many saved searches with five limits: a credit for replays, an allowance for new transitions, an input, slots, and commands. All five hold for every caller. This is proved.

**When the commands run out, every open search is settled.** Its missing replay is made, from the part of the credit that was set aside for just that, and its text is given. So it doesn't matter whether the last command was a page, a move or an opening. The caller need not keep a command back.

**Replays are promised, new pages aren't.** One call that is large enough always finishes a replay. A page only makes progress while some of the common allowance is left, and another search may use it up. Section 3 says exactly when.

I measured no clear cost in time beside CA26Q's desk, and no more memory.

## 2. How it works

The desk is CA26Q's, unchanged. Three things are around it:

- **Pages** are asked for with their own quota or with what is left of the allowance, whichever is smaller. If the allowance stopped a page, it is called `out-of-pages`, as in CA26H, and still brings the answers that were found.
- **Two balances.** The credit pays only for transitions that are made again, and the allowance only for new ones.
- **The cap.** The first command after the last one isn't served. In its place come `out-of-commands` and one line for each open search: its text, or `wrong-number` if the search ends before the number of its text.

A caller that says it is done gets no such lines. It asked for nothing more.

## 3. When progress is promised

| What is asked | Progress | Name in `CA27Q.Right` |
| --- | --- | --- |
| Work on a replay with r transitions missing, and a call for at least r | Always decided: it comes to the number, or the number is wrong. Whatever other searches did meanwhile | `will-decide`, `kept-for-it` |
| A page of a search that is ready | A new transition is made **exactly if** the search isn't over, the page asks for an answer and for a transition, and some of the allowance is left | `progress`, `progress-needs` |
| A page of a search that is still replaying, or refused | Never | `progress-needs` |
| The end of the commands | Every open search is decided, also those in the middle of a replay | `at-cap`, `cap-right` |

Two things are **not** promised. Nobody reserves a part of the allowance, so one search can use all of it. And a move begins the replay again, so a caller can spend its commands and the credit on moves. Even then the cap gives the text.

## 4. What is proved

For every client of `Saved.Opening`, every caller, all stores and all limits, with the reservation.

| Statement | Name |
| --- | --- |
| Replays made, credit set aside and credit free are the credit given. New transitions and the allowance left are the allowance given. The same for the input and the slots | `balances` |
| Over all that is printed, the cap included: replays, new transitions and symbols read don't exceed what was given, and there are at most m + 1 + S lines for m commands and S slots | `limits` |
| At the cap there is one line for each open search, in order. It has the text for the search's number exactly if the search has so many transitions. It costs no more than what was set aside for that search | `at-cap`, `cap-right` |
| Such a text is accepted by Saved | `text-again` |
| It is CA26Q's desk with the quotas cut down | `one-desk` |
| If the allowance covers all quotas asked for, and the commands suffice, all is as at CA26Q's desk | `quotas-cover` |
| `out-of-pages` is only said when the allowance is used up and the page would have needed more | `short-means`, `in-full` |
| The answers of each page are those of the search that never stopped | `pages-right` |

## 5. Small cases

`Controls`, with all that is seen written by hand. The search has 9 transitions, with answers after 3 and 8.

| Case | What is seen |
| --- | --- |
| Two searches and an allowance of 7 | The first page takes 5, the second asks for 4 and gets 2, and a third gets none. A replay afterwards is still paid from the credit (`competing`) |
| An allowance used up by a page's own quota | That page isn't short, and the next one is (`exact`). At the end of the search neither is (`exact-end`) |
| The last command is a page | The text is for the place after it (`after-page`) |
| The last command is an opening, a part of a replay, or a move | 3, 2 and 8 transitions are made at the cap, and then the text is there (`last-replay`) |
| The same move with one credit less | It is declined, and the text needs no replay (`declined-move`) |
| A number past the end | Found at the cap after 9 transitions; the other search has its text (`overrun`). Also when it was found before (`overrun-before`) |
| No reservation | One search spends the other's part, and at the cap 2 transitions are unpaid (`unpaid-end`). With it, the second isn't opened (`paid-end`) |

**Checks that must fail,** each with an accepted twin in the same file:

- `NoReservation`: both texts at the cap, claimed for a shared credit.
- `PromisedPages`: a page of 3 transitions, claimed after another search has left 2.
- `EndNotTold`: a caller that expects a text from every search, and forgets the wrong number.

## 6. The compiled client

`run.py check` compares it with a second model, on Saved's coin queries. No proof is compiled in.

- **Callers.** 20,000 runs of 2,000 random callers print what is expected, with every kind of verdict.
- **At the cap.** 5,860 searches were open there with the reservation: 4,930 gave their text and 930 were wrong numbers. In 2,227 runs a replay was still to be made. With the shared credit 304 searches weren't paid.
- **Again.** Each of the 121 different texts was opened by a new process with just enough credit. It came to its number and went on.

**Transitions as GHC counts them,** the same for all pairs of stores. The search has 126.

| What is done | Credit | Allowance | Made again | of them at the cap | New | Counted by GHC |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 40 and 60 opened, no command left | 100 | 9 | 100 | 100 | 0 | 100 |
| The same, one of them after 25 | 100 | 9 | 100 | 75 | 0 | 100 |
| Both come there, two pages of 30 with 50 left, a move, no command left | 170 | 50 | 170 | 70 | 50 | 220 |
| The same with one less, so the move is declined | 169 | 50 | 100 | 0 | 50 | 150 |
| A number one past the end, no command left | 127 | 9 | 126 | 126 | 0 | 126 |

**Time.** GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else running, one process for each run, whose start takes 3 ms (3 to 5). "Most live" is from a separate run in which every collection sees all live data. Both desks are printed by the same function. This is for lists, from the number 56,811. The compressed store and all samples are in [`agda/ca27q/recorded/`](../../agda/ca27q/recorded).

| What is done | Desk | Median ms (range) | Allocated MB | Most live MB |
| --- | --- | ---: | ---: | ---: |
| One opening and its replay | CA26Q | 250 (243 to 330) | 578 | 0.5 |
| | both limits | 313 (306 to 326) | 578 | 0.5 |
| | both limits, the replay at the cap | 304 (250 to 365) | 578 | 0.5 |
| A page of 50,000 transitions | CA26Q | 610 (559 to 630) | 979 | 0.5 |
| | both limits | 614 (605 to 628) | 979 | 0.5 |
| 5,000 pages of 1 answer | CA26Q | 359 (329 to 413) | 961 | 1.3 |
| | both limits | 399 (318 to 446) | 964 | 1.3 |
| Five openings, all kept | CA26Q | 1,579 (1,293 to 1,656) | 2,890 | 2.0 |
| | both limits | 1,615 (1,267 to 1,637) | 2,890 | 2.0 |
| | both limits, the replays at the cap | 1,479 (1,311 to 1,529) | 2,890 | 0.5 |

- **The first pair differs by 63 ms, and I don't take it for a cost.** The allocation is the same, the ranges overlap, and on the compressed store both medians are 193 ms.
- **At the cap one search is replayed after the other.** Each is dropped once its text is written, so five need no more memory than one.
- **The number before a page is looked at before the page is made.** Without that, 113 MB stay live during a page of 50,000 transitions, with all results right. I made that version to see it. `run.py check` compares the live data of the two desks.

## 7. Limits

- **The size of the output isn't bounded,** only the number of lines. A page may have many answers. CA27I bounds the symbols for one opening, and the two aren't combined.
- **The cap has work of its own.** It can be as much as the whole credit, and a caller can't stop it. It is within the credit that was given.
- **Hoarding.** An open search keeps its part of the credit until it is replayed, closed or refused. There is one owner. The allowance isn't reserved for anybody.
- The five numbers don't bound the time for a transition, nor memory: many kept searches each keep their session.
- Finite trees and steps of one. The proofs are about the Agda functions. That the compiled client does just this work is a test.

## 8. Recommendation

1. If saved searches are ever served to several callers, settle the open ones when the commands run out. A rule to keep one command back isn't enough: the last allowed command may leave a replay unfinished.
2. Keep the reservation for replays. Without it the texts at the cap can't be promised.
3. Say plainly that new pages aren't promised. Whoever needs that should give each search an allowance of its own (CA26H).
4. Nothing of Saved needs to change for this, and nothing is proposed for it here.

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca27q/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 73dbf3ae2cf5d35c39f2c5f4be0ad9861edc186f`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca27q/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=73dbf3ae2cf5d35c39f2c5f4be0ad9861edc186f agda/scripts/check.sh`

The last runs all eleven parts, and CI runs the same parts on every head of the pull request.
