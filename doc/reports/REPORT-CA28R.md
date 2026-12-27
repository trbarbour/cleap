# Report: step CA28R (output room and ordinary work together)

27 December 2026 · Claude for Timothy Barbour · Brief CA28R in `doc/TASK-AGDA-CA28.md` (#1037) · Trace [`doc/trace/CA28R.md`](../trace/CA28R.md) · Base `7d2ed620e4f2d8f172b2ced959d7d703ca1903de` · Sources [`agda/clients/CA28R/`](../../agda/clients/CA28R), [`agda/test/refused/CA28R/`](../../agda/test/refused/CA28R), [`agda/ca28r/`](../../agda/ca28r)

## 1. Answer

**The limits on output and on work go together over `Saved.Funded` as it is.** A session gets three numbers once: a credit for replays, an allowance for new transitions, and a room for all symbols that it sends. None is ever overdrawn, whatever the events are.

**A page that doesn't fit costs its work and loses nothing.** A notice is sent in its place. The search and its text are those from before the page, and just what the page had made is taken from the allowance. So a caller can ask again, or for less, and gets each answer once.

**The work has to be charged.** If a withheld page is paid back, the same page four times makes 240 transitions with an allowance of 200.

**The price is memory during a large page:** 114 MB live for a page of 50,000 new transitions, sent or not, against 0.5 MB with a credit alone. It is 3 MB for pages of 1,000. The allowance adds nothing to what the room costs (CA27I).

## 2. How it works

| Number | Pays for | Rule of |
| --- | --- | --- |
| Credit | transitions made again, up to the search's number | `Saved.Funded` |
| Allowance | new transitions tried for pages, sent or not | CA26H |
| Room | replies, notices, refusals, and the text to store | CA27I |

| Event | If its reply fits | If not |
| --- | --- | --- |
| Page | sent, and the search goes on | a notice; the search from before the page; its work is charged |
| Work, move | sent | a notice; the search goes on, as at CA27I |
| Any, with no room for a notice | | not taken; the text is all that comes |

A page that the allowance ends has a name of its own, `out-of-pages`, and the length of any other page with the same answers. A declined move is told in full, or by a notice if there is no room for that. Neither changes the search.

**A refused text is a reply too.** CA27I left it outside the room. Here it is a frame with a number for Saved's reason, and so is "this text is longer than the room". If the frame doesn't fit, nothing is sent.

## 3. What is proved

For every client of `Saved.Opening`, query, text, store, all three numbers, way of writing replies, notice and list of events. A caller that decides by what it was told makes one such list.

| Statement | Name in `CA28R.Right` |
| --- | --- |
| **A withheld page** keeps the search and its text, and replays nothing. The allowance pays for its work, and the room for the notice | `held-page` |
| New transitions, withheld pages included, and the allowance left are the allowance given. With replays they are at most both numbers | `tried-is`, `both-accounts`, `never-more` |
| They are those of the pages sent and of those withheld, and the number goes on by the first only | `sent-or-held`, `number-is` |
| **Tries.** Withheld pages that did any work are at most as many as the allowance, and notices of any kind at most as many as the room has symbols | `few-tries`, `few-notices` |
| After withheld pages in a row it is the search from before the first | `after-tries` |
| **Delivery.** The search is `Saved.Funded`'s on the events without the withheld pages. The pages sent have no gap, and the text goes on from the last of them | `recovered`, `one-search`, `position-told` |
| **Room.** Everything that is sent fits, a refusal included | `within-room`, `all-within` |
| Once the search was ready its text can be sent after any events, and opens again | `can-store`, `opens-again` |
| If the allowance and the room are enough, everything is as `Saved.Funded` shows it | `agrees` |

`few-notices` needs a notice of at least one symbol.

**No theorem of CA27I had to be proved again.** Each event here is one of CA27I's with a quota cut down to the allowance (`is-bounded`), so its theorems hold for one event, and those for lists follow by adding up.

## 4. Small cases

`Controls`, with all that is said written by hand. The search has 18 transitions, with answers after 6, 8, 15 and 17.

| Case | What is seen |
| --- | --- |
| A page that just fits, and one symbol less | the page, or a notice. Then the text is for 8 again, and 7 transitions are gone (`fits`, `doesn't-fit`, all stores) |
| The same page again and again, allowance 17 | 10 and 7 are charged. The third makes nothing, and says that the allowance is used up (`repeated`) |
| The same with one symbol less | that reply has no room either, so only a notice comes (`repeated-short`) |
| A smaller page after a withheld one | its answer comes (`smaller-page`) |
| The number goes from 8 to 10, and the text grows by two symbols | an empty page is withheld because of the text alone (`digit`, `digit-short`) |
| A move without credit | declined, and the next page comes; or a notice (`declined-move`, `declined-short`, all pairs) |
| No allowance; no credit | `no-allowance`, `no-credit` |
| A damaged text, and one longer than the room | a frame, or nothing if it doesn't fit (`refusals`) |

**Checks that must fail,** each with an accepted twin in the same file:

- `PaidBack`: the client that pays withheld pages back, with the output of the right one.
- `PassedBy`: the client that goes on after a withheld page, claimed to store the text from before it.
- `FreeTry`: a withheld page, claimed to cost nothing.

## 5. The compiled client

`run.py check` compares it with a second model, on Saved's coin queries. No proof is compiled in.

- **Texts.** 32,148 runs print what is expected. No bare output is longer than its room, and 1,995 fill it. With an allowance that covers all, CA27I's client prints the same.
- **All answers.** 569 openings, each on the text that ended the output before, gave all answers of 144 searches in order, with 524 notices and 228 pages ended by the allowance. The client that goes on after a withheld page gave others in 32 of them.
- **Refusals.** 935 texts are refused with the number of Saved's reason, and in silence with a room under 4.

**Transitions as GHC counts them,** the same for all pairs of stores. The search has 126, and is opened at 40 with a credit of 40, or 80 for the move.

| What is done | Allowance | Room | Withheld replies | Made again | New | Of withheld pages | Counted by GHC | Text for |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A page of 60, just enough room | 200 | 57 | 0 | 40 | 60 | 0 | 100 | 100 |
| One symbol less | 200 | 56 | 1 | 40 | 60 | 60 | 100 | 40 |
| And then a page of 5 | 200 | 56 | 1 | 40 | 65 | 60 | 105 | 45 |
| The same page four times | 200 | 56 | 4 | 40 | 200 | 200 | 240 | 40 |
| The same, paid back (wrong) | 200 | 56 | 4 | 40 | 240 | 240 | 280 | 40 |
| A move, and a page that the allowance ends | 30 | 81 | 0 | 80 | 30 | 0 | 110 | 70 |

**Time.** GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 4 ms (3 to 4). "Most live" is from a separate run in which every collection sees all live data. All clients write replies by the same function. This is for lists, after a replay of 56,811 transitions. The compressed store and all samples are in [`agda/ca28r/recorded/`](../../agda/ca28r/recorded).

| New work | Client | Median ms (range) | Allocated MB | Most live MB |
| --- | --- | ---: | ---: | ---: |
| 5,000 pages of 1 answer | credit alone (CA25T) | 390 (375 to 511) | 659 | 1.0 |
| | with a room (CA27I) | 503 (491 to 533) | 1,085 | 1.0 |
| | all three | 510 (466 to 538) | 1,088 | 1.0 |
| 50 pages of 1,000 transitions | credit alone | 635 (571 to 755) | 989 | 0.5 |
| | with a room | 663 (649 to 850) | 994 | 3.2 |
| | all three | 700 (654 to 955) | 994 | 3.2 |
| | all three, no page sent | 376 (359 to 555) | 651 | 3.2 |
| A page of 50,000 transitions | credit alone | 641 (613 to 834) | 989 | 0.5 |
| | with a room | 994 (960 to 1,083) | 989 | 114 |
| | all three | 1,006 (951 to 1,354) | 989 | 114 |
| | all three, not sent | 1,005 (986 to 1,337) | 989 | 114 |

- **The allowance has no price of its own here:** it allocates 3 MB for 5,000 pages, and the times of CA27I's client and this one overlap in every row.
- **Tries don't add up in memory.** 60 withheld pages of 2,000 keep as much as one, 5.7 MB.
- **Withheld pages of 1,000 are cheaper than sent ones** only because they are the same page 50 times, from the same place.

## 6. Limits

- **A notice doesn't say why.** With little room, "the allowance is used up" doesn't fit either (`repeated-short`). A caller that must know asks for less, or has more room.
- **The bounds are on transitions and symbols,** not on time or memory. A page is made and written out before it is measured.
- **The text can get shorter when the number grows,** because of its check number. So the room that is enough can't be told from the last text alone, and `agrees` asks for the longest on the way.
- One search and one client. The desk of CA26Q and CA27Q, whose searches share their numbers, is not part of this.
- Finite trees and steps of one. The proofs are about the Agda functions. That the compiled client does just this work is a test.

## 7. Recommendation

1. A server that limits its output should limit the work of pages too, and charge pages that it couldn't send.
2. Keep pages small, up to about 1,000 transitions, since the search from before each is kept.
3. `Saved.Funded` needs no change for this. Whether to offer a session with all three numbers beside it is a question for later, once somebody needs it.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca28r/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 7d2ed620e4f2d8f172b2ced959d7d703ca1903de`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca28r/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=7d2ed620e4f2d8f172b2ced959d7d703ca1903de agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request.
