# Report: step CA29K (a bound on the output of a desk of saved searches)

27 December 2026 · Claude for Timothy Barbour · Brief CA29K in `doc/TASK-AGDA-CA29.md` (#1148) · Trace [`doc/trace/CA29K.md`](../trace/CA29K.md) · Base `b19ded70933e805712f383c5b68402905aaaf960` · Sources [`agda/clients/CA29K/`](../../agda/clients/CA29K), [`agda/test/refused/CA29K/`](../../agda/test/refused/CA29K), [`agda/ca29k/`](../../agda/ca29k)

## 1. Answer

**Many saved searches can share one bound on all that is sent, and none of them can lose its place.** The desk is CA27Q's, unchanged, with a sixth number: a room for every symbol of its output. This is proved for every caller and all limits.

**Each open search has room for its last frame from the moment it is opened.** When the commands or the room run out, it gets the text at its number, or hears that the number is wrong. Whatever the other searches do, they can't use that room, nor the replays that the frame needs.

**A page that doesn't fit is undone, and its work stays charged.** An opening whose last frame has no room is undone too. A notice comes in both cases.

**The price** is that a large page keeps the search from before it, as at CA28R (113 MB for 50,000 transitions, 3 MB for 1,000), and about 0.03 ms for each command and open search.

## 2. How it works

What is owed is computed from the table of open searches: for each the longer of its two possible last frames, and 3 symbols for the word that announces them. It isn't stored.

| Situation | What happens |
| --- | --- |
| No notice fits beside what is owed | the command isn't taken, and all last frames come now |
| The reply fits beside what is owed **after** the command | it is sent |
| It doesn't, for a page or an opening | a notice; every search is where it was; new transitions, and symbols read, stay charged |
| It doesn't, for anything else | a notice; the command has taken place |
| No command is left | all last frames come |
| The room is under 3 when the desk is opened | no desk; a notice if there is room for its 2 symbols, or else silence |

What is owed changes only with a page, an opening or a closing. A page can raise it, since a text grows with its number.

**The contract for a caller that gets a notice:** a page or an opening hasn't happened, anything else has. So the caller can go on, and at the latest the last frames say where each search is.

## 3. What is proved

For every client of `Saved.Opening`, every caller, all limits, and every way of writing the words, the notice and the last word.

| Statement | Name in `CA29K.Right` |
| --- | --- |
| **Everything sent fits in the room,** last frames included, and also if no desk could be opened. Replays, new transitions, symbols read and lines are within their numbers too | `limits`, `within-room` |
| Replays, new transitions, input and slots add up exactly, with those behind notices | `balances` |
| **Recovery.** When the commands or the room run out, every open search has its frame: the text at its number if the search has so many transitions, and otherwise "wrong number" | `recovered`, `last-frames` |
| **The end is bounded.** It replays at most what was set aside for that, makes nothing new, reads nothing, has one line for each search and one more, and sends at most what is owed | `cap-bounded` |
| After a notice for a page or an opening all searches are as they were | `undone` |
| A number goes on by just the new transitions of a page that was sent, and stays if it wasn't | `number-goes-on` |
| The answers that are sent are those of the search that never stopped | `pages-right` |
| A reply that fits is sent. If all were sent, everything is as at CA27Q's desk | `sent-if-fits`, `agrees` |

**One theorem carries the rest.** `took` says that each command is not taken, or served as at CA27Q's desk, or answered by a notice. So CA27Q's theorems for one command apply, and only what is owed had to be followed: no command but a page and an opening can raise it (`owes`).

## 4. Small cases

`Controls`, with all that is said written by hand. The search has 18 transitions, with answers after 6, 8, 15 and 17.

| Case | What is seen |
| --- | --- |
| Two searches at 0. The first makes two pages, then the second one. The room fits exactly | all pages, and both texts, to the last symbol (`competing`, all pairs of stores) |
| One symbol less | the page of the second is withheld, its 6 transitions are charged, and its text is for 0 (`competing-short`) |
| The last command is a move | the replay of 15 is made at the end, and the text comes (`final-move`). With one symbol less the move is told by a notice, and made (`final-move-short`) |
| One of two numbers is past the end | "wrong number" after 18 replays, and the text of the other (`overrun`) |
| The number goes from 8 to 10, and the text grows | the empty page fits exactly, or is withheld (`grows`, `grows-short`) |
| The same page again and again, allowance 17 | 10 and 7 are charged, then nothing is left (`tries`) |
| A second opening without room | withheld, no name given, its text paid for. After the first is closed it is opened (`no-room-for-two`) |
| Rooms of 3, 2 and 1 | only the last word; only a notice; silence (`small-rooms`) |

**Checks that must fail,** each with an accepted twin in the same file:

- `FirstCome`: a desk that keeps nothing for open searches. In a room of 25 it sends 97 symbols, where the right one sends 7.
- `GrowsPast`: a desk that keeps what the texts needed before the command. It sends one symbol too many.
- `PaidBack`: a desk that pays withheld pages back. With an allowance of 17 it makes 30 transitions.

## 5. The compiled client

`run.py check` compares it with a second model, on Saved's coin queries. No proof is compiled in.

- **Callers.** 20,676 runs of 600 random callers print what is expected, and no bare output is longer than its room. 4,358 use its last symbol. An opening was withheld in 3,850, a page that had done work in 323, and 841 replayed something at the end. With much room the output is that of CA27Q's desk, symbol for symbol.
- **All answers.** Two searches were stored whenever the room or the commands ended, and opened again from their last frames by a new process, until both were over. In 120 pairs, with 344 runs and 246 notices, each answer came once. The frames were taken apart by a reader that knows only the commands.
- **Wrong desks.** More than the room was sent in 793 of 1,845 runs if nothing is kept, and in 656 if growth is forgotten. With withheld pages paid back, 11 of 323 runs made more than the allowance.

**Transitions as GHC counts them,** the same for all pairs of stores. The search has 126, and is opened at 40 and at 60.

| What is done | Room | Sent | Made again | Of them at the end | New | Of withheld pages | Counted by GHC |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Both opened, and then no room | 116 | 116 | 100 | 100 | 0 | 0 | 100 |
| Both come there; three pages of 40 without room, 100 allowed | 128 | 126 | 100 | 0 | 100 | 100 | 200 |
| One page of 40 sent and one not, a page of 1, and a move | 141 | 138 | 100 | 0 | 81 | 41 | 181 |
| One opened at 127, past the end | much | 17 | 126 | 126 | 0 | 0 | 126 |

**Time.** GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 4 ms (3 to 5). "Most live" is from a separate run in which every collection sees all live data. Both desks write their words by the same function. This is for lists, with a number of 56,811. The compressed store and all samples are in [`agda/ca29k/recorded/`](../../agda/ca29k/recorded).

| What is done | Desk | Median ms (range) | Allocated MB | Most live MB |
| --- | --- | ---: | ---: | ---: |
| One opening, its replay at the end | CA27Q | 352 (341 to 395) | 578 | 0.5 |
| | with a room | 342 (338 to 357) | 578 | 0.5 |
| A page of 1,000 transitions | CA27Q | 362 (351 to 421) | 587 | 0.5 |
| | with a room | 354 (349 to 398) | 588 | 3.2 |
| A page of 50,000 | CA27Q | 688 (682 to 992) | 979 | 0.5 |
| | with a room | 1,012 (988 to 1,066) | 979 | 113 |
| | with a room, withheld | 1,011 (989 to 1,020) | 979 | 113 |
| 5,000 pages of 1 | CA27Q | 418 (411 to 446) | 659 | 1.3 |
| | with a room | 566 (558 to 581) | 1,114 | 1.3 |
| The same with five searches open | CA27Q | 1,933 (1,927 to 1,988) | 2,973 | 2.8 |
| | with a room | 2,605 (2,583 to 3,407) | 5,181 | 2.8 |

- **Replays cost nothing more,** at the end or before, and keep no old search.
- **Each command writes what is owed twice,** before and after it, only to measure it. That is the difference in the last two loads: about 90 KB for each command and open search.

## 6. Limits

- **Nothing is promised about fairness.** One search can use all free room, commands and new work. Only its last frame is each search's own.
- **A notice doesn't say why.** The caller knows which command it was, and so whether it took place.
- **A search whose number was found to be wrong still has the room for a text** until it is closed. That is more than it needs.
- **A caller that says it is done gets no last frames,** as at CA27Q's desk. It has to ask for the texts, or for one command too many.
- **The bounds are on transitions and symbols,** not on time or memory. A page is made and written before it is measured.
- Finite trees and steps of one. The proofs are about the Agda functions. That the compiled client does just this work, and that the frames can be told apart, are tests.

## 7. Recommendation

1. A service for several searches can bound its output without a protocol for recovery: set the last frames aside when a search is opened, and settle at the end.
2. Compare a reply with what is owed after it, not before.
3. Keep pages small, up to about 1,000 transitions. CA29L looks at the memory of large ones.
4. With many slots, a sum that is kept up to date would save the writing. That needs a proof that it stays the sum. It isn't worth it for five.
5. Nothing in Saved needs to change, and I don't propose to offer this desk before somebody needs it.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca29k/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base b19ded70933e805712f383c5b68402905aaaf960`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca29k/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=b19ded70933e805712f383c5b68402905aaaf960 agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request.
