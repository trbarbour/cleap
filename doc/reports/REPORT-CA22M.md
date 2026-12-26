# Report: step CA22M (a counted client that begins again on either store)

26 December 2026 · Claude for Timothy Barbour · Brief: CA22M in `doc/TASK-AGDA-CA22.md` (PR 753) · Trace [`doc/trace/CA22M.md`](../trace/CA22M.md) · Base `768da08115ddf1784b9982a71c1fa44fc60bc8d9`, which has CA21A, B, C and D · Sources [`agda/clients/CA22M/`](../../agda/clients/CA22M), [`agda/test/refused/CA22M/`](../../agda/test/refused/CA22M), [`agda/ca22m/`](../../agda/ca22m)

## 1. Answer

**The four parts fit into one client, and it can't be told from a search that never stopped.** It keeps one number. After any page it can put its search away, take the list or the compressed store, check the number in calls of any size, and read on. Every later page, number and status is the same. This is proved for every tree, first limit, store and order of events.

**A number from outside is safe.** If it is larger than the whole search, no page is ever shown for it. The client says so after at most as many transitions as the search has, however large the number is.

**The end of the search and an overrun are told apart.** The number of the whole search is accepted, and its next page is empty and says `exhausted`. One more is `no such number`.

**The compiled client makes exactly the transitions that it should,** for all four pairs of stores, and as many in many small calls as in one.

## 2. The client

[`CA22M.Client`](../../agda/clients/CA22M/Client.agda) takes three events and shows one thing for each.

| Event | What it does | What is shown |
| --- | --- | --- |
| `allow w` | Goes on with the check, by at most `w` transitions | `there`, `missing m` or `no-such-number` |
| `page r` | Asks for the next page, if the check has reached the number | The answers, the new number and the status |
| `move-to h` | Puts the search away and begins again with the store `h` | How much is missing |

A call of the check is CA21A's counted request for as many answers as transitions. Only its quota or the end of the search can stop it. So it is bounded, works on either store, and says how far it came.

## 3. What is proved

`T` is a number, `N` the transitions of the whole search, and `es` any list of events. Names are in `CA22M.Exact`.

| Statement | Name |
| --- | --- |
| For `T` up to `N`, what is shown is what a reader of one list search sees, who knows no store and no replay | `as-read` |
| For the number of a history, that is what comes after the history | `after-history` |
| For `T` above `N`: `missing` until the calls together have made `N` transitions, and then `no-such-number` | `overrun` |
| For such a number no page is shown, and it is never `there` | `no-page` |
| Only the sum of the allowances matters for what follows | `in-parts`, `overrun-in-parts` |
| The session that the client holds is the one that belongs to its number | `holds` |
| Two such sessions, on any stores, serve answers of the same certified origin at the same place of the next page | `same-origins` |

`as-read` covers a move after a page, a move in the middle of a check, pages asked for too early and repeated moves, since they are all events. What the two readers say is written in `expected` and `hopeless`.

The definitions composed are CA21A's `more-counted-in` with `same-reply-in` and `same-next`, CA20J's `at-most-all`, CA19J's `serve-is`, CA11J's `more-alike` and CA19I's `same-origin-on-pages`. CA21B gives the sum of the transitions and `spent-++`, and CA21D the comparison with the allowance.

**What isn't used of CA21C and CA21D:** their central theorems. CA21C's says that one replay on the other store goes on rightly, and CA21D's is about a check on the list. Here both are cases of `as-read`, proved directly.

## 4. Smallest separating examples

The tree `deep` has 9 transitions, and `pairs` has the answers 7 and 7, after 5 and 7 of its 8.

| Number | Events | Shown |
| --- | --- | --- |
| 9 of `deep` | `allow 8`, `allow 1`, a page | missing 1, there, no answers and `exhausted` |
| 10 of `deep` | the same | missing 2, no such number, no such number |
| 5 of `pairs`, all transitions so far | check, a page | the second 7 |
| 2 of `pairs`, only those since a restart at 5 | check, a page | the first 7 again |

These are in `CA22M.Controls`, for both stores where it matters. The refused file `EndRefused` refuses the 9, and `OverrunTaken` takes the 10.

`one-origin` has equal answers with different origins. The compressed store has served two answers of `draws`. The list gets to the same number by a check in two calls. The next `(2 , 0)` is the same occurrence on both, though the value also came before.

## 5. The compiled program

`run.py check` passed:

- **Small searches:** 773 runs printed what a separate model in Python expects. They have all four pairs of stores, a move after each page, checks in one, a few and many calls, and numbers up to and past the end.
- **From process to process:** 96 pages, each from a new process that got nothing but the last printed number, with the stores in turn.
- **No proof** is compiled into the client.

**What GHC counted**, without its optimiser. Openings of rounds aren't in these numbers. The four pairs of stores gave the same numbers.

| Three pages, with | 128 equal answers | One answer beside failing trees |
| --- | --- | --- |
| No restart | 183 | 442 |
| A move after each page, checked in one call | 489 | 877 |
| The same, in calls of 10 | 489 | 877 |
| Wrong: begins the check again at each call | 2,735 | 6,019 |

All but the last row are exactly what the model expects. The client of the last row prints the same text, so only the count finds it. A number of 31 digits cost 255 transitions, which is the whole search.

**Cost of a check, and then one page.** Seven rounds after a warm-up, interleaved, a new process each time. The time is that of the whole process.

| What is checked | Store | The check | Median ms (least to most) | Allocated MB | Most live MB |
| --- | --- | --- | --- | --- | --- |
| 131,070 transitions with 65,535 equal answers, depth first | List | One call | 27 (26 to 27) | 53.6 | 1.60 |
| | | Calls of 10,000 | 24 (24 to 25) | 53.6 | 0.18 |
| | | Calls of 100 | 27 (26 to 27) | 69.3 | 0.24 |
| | Compressed | One call | 20 (20 to 21) | 77.2 | 1.60 |
| | | Calls of 10,000 | 18 (18 to 19) | 77.2 | 0.18 |
| | | Calls of 100 | 19 (19 to 20) | 92.9 | 0.24 |
| A gap of 131,086 transitions without an answer | List | One call | 87 (84 to 87) | 67.2 | 19.72 |
| | | Calls of 10,000 | 87 (85 to 89) | 67.3 | 19.73 |
| | | Calls of 100 | 90 (87 to 98) | 82.9 | 19.84 |
| | Compressed | One call | 154 (149 to 166) | 117.2 | 30.60 |
| | | Calls of 10,000 | 158 (154 to 169) | 117.3 | 30.61 |
| | | Calls of 100 | 151 (144 to 153) | 132.9 | 30.64 |

- **Smaller calls cost little time.** With 1,311 calls the median was at most 3 ms above that of one call. Each call allocates about 12 KB, its event and its line of output included.
- **Smaller calls hold fewer old answers.** A call holds the answers that it finds until it ends. With calls of 10,000 the most live data fell from 1.60 to 0.18 MB. In the gap there are none, and nothing changed.
- **Neither store is better at both.** That agrees with what CA11J says of them.

[`recorded/`](../../agda/ca22m/recorded) has the raw times. The most live data come from runs of their own with frequent collections, `-G1 -A256k -F0.1`, which aren't timed. Built by the pinned Agda with GHC's flag `-rtsopts`, and for the counts also `-O0 -prof -fprof-auto-top`. The helper stops a run at its limits of time and memory, and none was stopped.

## 6. Limits

- Finite trees, steps of one, and the two stores of CA11J.
- **A number doesn't say which search it belongs to.** One of another tree, first limit or version of the search is taken if it isn't too large. A stored checkpoint needs those beside it.
- A restart makes all saved transitions again. With one after every page, that grows with the square of the number of pages.
- An `allow` bounds the transitions and not the time of a single one, which depends on the program that is searched.
- The theorems say what is shown. The numbers of transitions in section 5 are finite tests of one compiled program, and the times are measurements of it.

## 7. Recommendation

1. **Offer restarts in this form if the shared session gets them:** one number, checked in calls, with the store named at each restart.
2. **Let the shared session report its transitions.** Everything here rests on it. That is a decision for Tim.
3. **Check in calls of some thousands of transitions, also for one's own number.** It cost no time here, and held fewer old answers.
4. **Store the tree's identity, the first limit and a version with the number.**

## 8. Reproducing this

- `cd agda/clients && agda CA22M/Exact.agda && agda CA22M/Controls.agda`
- `agda/caf2/run.sh roots $(cat agda/ca22m/roots.txt)`
- `python3 agda/ca22m/run.py check`, and `python3 agda/ca22m/run.py measure DIRECTORY`
- `python3 agda/caf3/gate.py inventory --base 768da08115ddf1784b9982a71c1fa44fc60bc8d9`
- `CLEAP_AGDA_BASE=768da08115ddf1784b9982a71c1fa44fc60bc8d9 agda/scripts/check.sh`

All run in the shell of `agda/toolchain.nix`, but the last, which enters it itself. The third is run by hand. CI runs the last one's eight parts.
