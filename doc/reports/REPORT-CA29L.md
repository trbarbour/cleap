# Report: step CA29L (smaller peak memory for a page that is sent as a whole or not at all)

27 December 2026 · Claude for Timothy Barbour · Brief CA29L in `doc/TASK-AGDA-CA29.md` (#1148) · Trace [`doc/trace/CA29L.md`](../trace/CA29L.md) · Base `b19ded70933e805712f383c5b68402905aaaf960` · Sources [`agda/clients/CA29L/`](../../agda/clients/CA29L), [`agda/test/refused/CA29L/`](../../agda/test/refused/CA29L), [`agda/ca29l/`](../../agda/ca29l)

## 1. Answer

**Chunks don't help.** A page of 50,000 transitions keeps 113 MB live at CA28R, and just as much if it is made by pages of 1,000. The answers of earlier chunks aren't the reason. What costs is the search from before the page, which is kept until it is known that the reply fits. It is the beginning of all that the page walks over, so nothing of that can be freed.

**Two ways work, and each has a price.** Both send a page as a whole or not at all, and charge all that is made.

| Way | Live, 50,000 transitions | Time, against CA28R | What changes for a caller |
| --- | ---: | --- | --- |
| Don't keep the search (`returning`) | 0.5 MB | a third less | After a page that didn't fit, the search has to be replayed up to its number, and the credit pays for that |
| Measure the page first, on a new search (`measuring`) | 0.9 MB | 37% more for a large page, ten times as much for ten pages of 1,000 | Each page costs a replay, uses the allowance twice, and gets half of it |

**The change can't be avoided with these sessions.** A session only goes forward. To be back at the checkpoint, one has to keep the session that was there, or replay. So exact recovery costs memory, or credit after a notice, or credit before each page.

**I recommend `returning` where large pages are needed,** and CA28R's session with pages of about 1,000 transitions (3 MB) otherwise. `measuring` is worth its price only if a caller can't bear a replay after a notice.

## 2. How it works

| | CA28R | `returning` | `measuring` |
| --- | --- | --- | --- |
| Needed before a page | nothing | credit for the number T, or else the search is kept as at CA28R | credit for T, or else the page is declined |
| Page of n transitions that fits | n new | n new | T made again, 2n new |
| Page that doesn't fit | n new; the search is ready | n new; the search is at T, and suspended | T made again, n new; the search is ready |
| Allowance P allows a page of | P | P | half of P |

`measuring` opens a new search for the same text, replays it, and makes the page there only to see whether the reply fits beside the text for its number. That search is then dropped. The real one isn't touched before that, so what it walks over is freed at once. Half of the allowance for the first time leaves enough for the second.

**In both, a page can be made by chunks** (`in-chunks`) without a change of what is sent.

**A page can't be given up early.** The text to store can get shorter when the number grows: 34 symbols at 10 and 32 at 11 in the small search, and 94 such places in the searches of `run.py`. So a reply that doesn't fit after the first chunk may fit at the end.

## 3. What is proved

For every client of `Saved.Opening`, query, both stores, all numbers, every way of writing replies, and every notice.

| Statement | Name in `CA29L.Right` |
| --- | --- |
| CA28R's session is the one that keeps the search and makes the page as a whole | `keeping-is` |
| **Whatever makes the page,** by chunks or not: if it doesn't fit, the search is just the one from before | `kept-exactly` |
| `returning` says, sends and charges the same as that session, for each page. Only the search after a withheld page differs: it is the one that a move to its own store gives | `returning-is` |
| The text to store is the same, and can be sent at once | `same-text` |
| A replay that the credit covers makes it ready at the same number, and every page then shows what it would have shown on the search that was let go | `comes-back`, `as-if-kept` |
| **What `measuring` measured is what comes the second time.** So a page that was found to fit does fit | `measuring-is` |
| Its reply is that of CA28R's session with half of the allowance | `as-with-half` |
| It makes just the number of transitions again. The new ones of both times are within the allowance. What it sends fits with the text after it, or else the search is the same session as before, with the replay paid | `measuring-covered` |

The last three are for a search that is ready at its number and has credit for one replay. That a ready session is at its number is assumed there, and CA23D's `good-after` proves it for all that `Saved.Funded` reaches. `as-if-kept` rests on one fact: two sessions at one number, also in different stores, give the same answers, number and status for each page (`same-page`).

**Not proved:** that chunks add up to the whole page. The model compares them, and `Controls` has seven kinds of pages by chunks of 1, 2 and 5. As chunks alone save nothing, and `kept-exactly` holds for any way to make a page, I left it at that.

## 4. Small cases

`Controls`, with all that is said written by hand, most of them for all stores. The search has 18 transitions, with answers after 6, 8, 15 and 17, and is opened at 8.

| Case | What is seen |
| --- | --- |
| Only the last answer doesn't fit | a notice, by chunks too. The next page gives the first of the answers again (`long-by-whole`, `long-by-chunks`) |
| The same, with the search not kept | at first only `suspended`, then the replay, then the page (`not-yet`, `long-returned`). With one less credit than is needed the search is kept (`short-of-credit`) |
| A later number with a shorter text | the page of 3 fits, though the first 2 of its transitions wouldn't (`shorter-by-whole`, `shorter-by-chunks`, `shorter-twice`) |
| An exact fit, and one symbol less | `fits-twice`, `doesn't-fit-twice`, `fits-returned`, `doesn't-fit-returned` |
| An allowance of 13 for a page of 7 | `measuring` makes 6 each time and doesn't reach the answer. With an allowance of 1 it makes nothing (`half-only`, `no-half`) |
| Credit one below the number | `measuring` declines the page (`no-replay`) |

**Checks that must fail,** each with an accepted twin in the same file:

- `GivesUp`: a client that gives a page up after its first chunk, with the lines of the right one.
- `ChargedOnce`: a client that makes a page twice and charges it once.
- `StillReady`: the search after a withheld page that wasn't kept, claimed to be ready.

## 5. The compiled client

`run.py check` compares all ways with a second model, on Saved's coin queries. No proof is compiled in.

- **Texts.** 46,040 runs print what is expected, and no bare output is longer than its room. 2,100 use its last symbol. By chunks everything is as at CA28R.
- **All answers.** Searches were stored whenever a limit ended the run, and opened again from the text at the end of the output. For each of the ways that don't keep the search, 144 searches gave all their answers in order, with 389 to 423 notices.
- **A mistake was found.** The first `half` counted down by twos, and ran out of memory with an allowance of 10³⁰. It uses the builtin division now.

**Transitions as GHC counts them,** the same for all pairs of stores. The search has 126, and is opened at 40 with a credit of 200 and an allowance of 200. The page is of 60.

| What is done | Way | Made again | New | Requests | Counted by GHC |
| --- | --- | ---: | ---: | ---: | ---: |
| The room is just enough | CA28R, or not kept | 40 | 60 | 2 | 100 |
| | by chunks of 7 | 40 | 60 | 10 | 100 |
| | measured first | 80 | 120 | 4 | 200 |
| One symbol less, a replay, a page of 5 | CA28R | 40 | 65 | 3 | 105 |
| | not kept | 80 | 65 | 4 | 145 |
| | measured first | 120 | 70 | 6 | 190 |

**Time and memory.** GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 4 ms (4 to 6). "Most live" is from a separate run in which every collection sees all live data. Each run replays 56,811 transitions first, and then does what the table says. This is for lists. The compressed store and all samples are in [`agda/ca29l/recorded/`](../../agda/ca29l/recorded).

| What is done | Way | Median ms (range) | Allocated MB | Most live MB |
| --- | --- | ---: | ---: | ---: |
| Ten pages of 1,000 | CA28R | 417 (414 to 428) | 677 | 3.1 |
| | not kept | 409 (405 to 437) | 677 | 0.5 |
| | measured first | 4,298 (4,249 to 4,327) | 7,044 | 0.9 |
| A page of 50,000 | CA28R | 1,007 (999 to 1,029) | 989 | 113.5 |
| | by chunks | 1,006 (1,000 to 1,044) | 989 | 113.5 |
| | not kept | 684 (681 to 689) | 989 | 0.5 |
| | not kept, by chunks | 687 (677 to 697) | 989 | 0.5 |
| | measured first | 1,383 (1,374 to 1,395) | 1,978 | 0.9 |
| The same, withheld, and a page of 1 | CA28R | 997 (991 to 1,102) | 989 | 113.6 |
| | not kept, and a replay | 1,019 (1,005 to 1,075) | 1,577 | 0.5 |
| | measured first | 1,400 (1,378 to 1,428) | 2,165 | 0.9 |

- **CA28R's extra third of time is the collector's,** which copies what is kept. That pays for the replay of `returning`: also after a withheld page it isn't slower here.
- **The answers of a page** stay live until it is sent or withheld. With 933 of them in 50,000 transitions that is 1.2 MB, and 33.5 MB if the search is kept. Nothing bounds this by the room, as a page can be too long by any amount.

## 6. Service semantics that change

- **`returning`:** a notice for a page can leave the search suspended. The caller has to pay a replay before the next page, and saying so needs room too: at least the 2 symbols of `there`. The text is the same and can always be stored. Without the credit the search is kept, so then the memory is CA28R's.
- **`measuring`:** each page needs a credit of the whole number, so many small pages from a large number are dear. A page that CA28R's session would send with the whole allowance can end at half of it. With an allowance of 1 no page goes on.
- **Both** stay atomic: no part of a page is seen before the whole is known to fit.

## 7. Limits

- What is live was measured with one compiler and one family of queries, and not proved.
- `returning` was measured for one withheld page. If most pages are withheld, each costs a replay, and the credit ends that.
- One search. CA29K's desk has the same cost for large pages, and there a replay after a notice would have to be reserved for every search. Nothing here was tried with it.

## 8. Recommendation

1. Don't build a service on chunks inside a page. They save no memory while the old search is kept, and nothing further when it isn't.
2. Keep pages at about 1,000 transitions if the caller can choose. Then CA28R's session is good enough.
3. For large pages use `returning`, and give the session one replay more of credit for each notice that is expected.
4. A session whose open subtrees were paths, and not the trees themselves, might be kept at the cost of its frontier. That would be a new store, and nothing here shows that it works.
5. Nothing in Saved needs to change.

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca29l/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base b19ded70933e805712f383c5b68402905aaaf960`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca29l/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=b19ded70933e805712f383c5b68402905aaaf960 agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request.
