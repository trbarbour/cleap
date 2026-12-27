# Report: step CA27I (a saved search whose whole output is bounded)

27 December 2026 · Claude for Timothy Barbour · Brief CA27I in `doc/TASK-AGDA-CA27.md` (#1016) · Trace [`doc/trace/CA27I.md`](../trace/CA27I.md) · Base `d4b040b4e08da41f331411834f5893cb8300a5ec` · Sources [`agda/clients/CA27I/`](../../agda/clients/CA27I), [`agda/test/refused/CA27I/`](../../agda/test/refused/CA27I), [`agda/ca27i/`](../../agda/ca27i)

## 1. Answer

**The output of an opening can be bounded, down to the symbol, and the search is never lost for it.** The caller gives a room, a number of symbols. All replies and the text to store at the end fit into it, whatever the events. This is proved for every way of writing replies.

**No answer is passed unseen.** If a page doesn't fit, a short notice is sent in its place, and the search is the one from before the page. The text to store goes on from the last page that was sent.

**The price is memory during a page.** The search before a page must be kept until its size is known. For 50,000 new transitions this is 114 MB instead of 0.5, and for 1,000 it is 3. So pages should be small. Replays cost nothing more.

## 2. What happens to an event

The room for the text to store is never given away. Let N be the length of the notice (2 symbols, `8.`), and P that of the text for the present position.

| Case | Reply | The search afterwards |
| --- | --- | --- |
| Less than N + P is left | none; no later event is taken either | as it was, and the text is sent |
| The reply and the text for the position after it fit | the reply | goes on |
| They don't fit, and it is a page | the notice | the one from before the page |
| They don't fit, and it is work or a move | the notice | goes on; what was charged stays charged |

Work and moves have no answers and don't change the number, so nothing is missed by going on.

**The text's length isn't monotone.** It has a check number of one to three digits. In the small example the text for 10 is two symbols longer than the one for 8. In others a larger number has a shorter text. So the length is computed for each position.

**Before the search was ready once** nobody knows that it has the number, so no text is sent. The caller's own text is still good.

## 3. What is proved

For every client of `Saved.Opening`, query, text, store, credit, room, way of writing replies, notice, and list of events.

| Statement | Name in `CA27I.Right` |
| --- | --- |
| All that is sent, the text included, is no longer than the room | `within-room`; from a text, `never-longer` |
| Replies, notices and the room left add up to the room given | `adds-up` |
| Once the search was ready, its text can always be sent. It opens again by either policy with any credit, at a number that the search has | `can-store`, `opens-again` |
| A notice leaves the text to store as it was. After a page the whole search is the one from before it | `not-passed`, `same-search` |
| The pages sent are, with no gap, those of one search on the list from the text's number on. The number to go on from is the one on the last page sent | `one-search`, `position-told` |
| It is CA25T's search on the events without the withheld pages: the same position, charges and pages. The credit for replays adds up as there | `recovered`, `accounts` |
| If the room covers the notice, the replies and the longest text on the way, nothing is withheld, and it is CA25T's search | `agrees` |

## 4. Small cases

`Controls`, with all that is seen written by hand. The search has 18 transitions, and a page from 8 has the answer 1 at 15. `there` has 2 symbols and that page 11.

| Room, beside the text at the end | What is sent |
| --- | --- |
| 13, and the text for 15 | both replies and the text for 15, and nothing is left (`exact`) |
| One less | `there`, the notice, the text for 8 (`one-short`) |
| 11, and the text for 10: an empty page from 8 to 10 | all of it (`digit`); with one less, the text for 8 |
| 10, and the text for 8: a page of no transitions | all of it (`empty`); with one less, the notice |
| 5, and the text for 8: a move whose reply doesn't fit | the notice, and the text, though the replay isn't finished (`moved`) |
| None but for the text | nothing is done, and no transition made (`only-text`) |

## 5. Checks that must fail

Each has an accepted twin in the same file.

- `OneSymbolShort`: the page with its text, in a room that has one symbol less.
- `AnswerPassed`: a client that goes on after a page that it didn't send, offered with the right text.
- `NoRoomForText`: a client that sends a reply as soon as that fits, offered with the text at the end.

## 6. The compiled client

It prints the symbols that the theorems are about, and nothing else, not even an end of line. `run.py check` compares it with a second model on Saved's coin queries. No proof is compiled in.

- **Texts.** 12,824 runs print what is expected, and no bounded one more than its room. In 991 the last symbol of the room was used, and in 428 the number gained a digit.
- **Enough room.** For 864 histories the least room without a notice was found. One symbol less isn't enough for any. In 452 it is more than what is printed in the end, because the notice or a longer text on the way must have room.
- **Slices.** 480 openings, each on the text that ends the output before, gave all answers of 144 searches in order, with 507 notices on the way. A client that goes on after a withheld page misses answers in 37 of these searches, and one that keeps no room for the text in 40.
- **Refusals.** 935 texts are refused as by Saved. A text that is longer than the room isn't opened, and no transition is made.

**Transitions as GHC counts them,** the same for all pairs of stores. The search has 126 transitions.

| What is done | Room | Printed | Withheld | Made again | Pages | Counted by GHC | Text for |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| From 40, a page of 60 | 57 | 57 | 0 | 40 | 60 | 100 | 100 |
| | 56 | 45 | 1 | 40 | 60 | 100 | 40 |
| From 40 all of the rest, and then one answer | 60 | 57 | 1 | 40 | 117 | 157 | 71 |
| From 40 a move whose reply has no room | 47 | 47 | 1 | 80 | 0 | 80 | 40 |
| From 0 to 10 | 51 | 51 | 0 | 0 | 10 | 10 | 10 |
| | 50 | 43 | 1 | 0 | 10 | 10 | 0 |

A withheld page costs its transitions, and they are made again if it is asked for again.

**Time.** GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else running, one process for each run, whose start takes 4 ms (3 to 5). "Most live" is from a separate run in which every collection sees all live data. CA25T's client writes its replies in the same way. This is for lists, from the number 56,811. The compressed store and all samples are in [`agda/ca27i/recorded/`](../../agda/ca27i/recorded).

| What is done | Client | Median ms (range) | Allocated MB | Most live MB | Symbols |
| --- | --- | ---: | ---: | ---: | ---: |
| Opened, a page of 1 answer | CA25T | 310 (257 to 457) | 588 | 0.5 | 62 |
| | bounded | 314 (284 to 353) | 588 | 0.5 | 62 |
| 5,000 pages of 1 answer | CA25T | 369 (323 to 469) | 659 | 1.0 | 60,062 |
| | bounded | 490 (392 to 523) | 1,085 | 1.0 | 60,062 |
| 50 pages of 1,000 transitions | CA25T | 619 (514 to 646) | 989 | 0.5 | 796 |
| | bounded | 664 (610 to 708) | 994 | 3.2 | 796 |
| A page of 50,000 transitions | CA25T | 595 (496 to 773) | 989 | 0.5 | 203 |
| | bounded | 896 (838 to 993) | 989 | 114 | 203 |
| | bounded, withheld | 950 (800 to 1,031) | 989 | 114 | 52 |

- **Each event costs 85 KB of allocation,** about 0.02 ms here, because the text of the position is written to know its length. A caller with many tiny pages could keep that length.
- **A replay holds nothing.** In a first version it did: 168 MB were live, with all results and counts right. The old search was kept in case a reply had to be withheld, though only a page needs that. GHC also moved my first repair behind the replay. `run.py check` now compares the live data with CA25T's.

## 7. Limits

- **The refusal of an opening isn't counted.** It is one line, before the bounded output begins.
- **Time isn't bounded by the room.** A withheld page has been worked for. The notices bound how often, and the caller's quota how much. An allowance for new transitions is CA26H, which wasn't in main and isn't used here. Nor is CA26Q.
- **Memory before sending.** A reply is built whole before its length is known, however long it is. Only its sending is bounded.
- The room is for one opening. A bound over several isn't shown.
- After an event that isn't taken the opening is over. A smaller request would not help, since not even a notice fits.
- Finite trees and steps of one. The proofs are about the Agda functions. That the compiled client does just this work is a test.

## 8. Recommendation

1. If saved searches ever answer over a channel with a limit, weigh each reply together with the text that follows it. The simpler rule loses the place.
2. Roll back pages only, and keep pages small, up to about 1,000 transitions.
3. Nothing of Saved needs to change for this.

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca27i/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base d4b040b4e08da41f331411834f5893cb8300a5ec`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca27i/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=d4b040b4e08da41f331411834f5893cb8300a5ec agda/scripts/check.sh`

The last runs all eight parts, and CI runs the same parts on every head of the pull request.
