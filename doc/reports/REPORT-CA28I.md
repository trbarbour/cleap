# Report: step CA28I (pages that may be vetoed after inspection)

27 December 2026 · Claude for Timothy Barbour · Brief CA28I in `doc/TASK-AGDA-CA28.md` (#1037) · Trace [`doc/trace/CA28I.md`](../trace/CA28I.md) · Base `7d2ed620e4f2d8f172b2ced959d7d703ca1903de` · Sources [`agda/clients/CA28I/`](../../agda/clients/CA28I), [`agda/test/refused/CA28I/`](../../agda/test/refused/CA28I), [`agda/ca28i/`](../../agda/ca28i)

## 1. Answer

**A page can be made, looked at, and refused, and nothing is lost by it but the work.** After a veto the search is exactly the one from before the page. What was tried stays charged, so the total work has a fixed bound however often a caller vetoes. Both are proved for every caller and every Boolean admission function.

**A veto is only safe if its work is charged.** If a vetoed page is paid back, an allowance of 50 transitions lets six vetoed pages make 120, and there is no bound at all.

**The price is memory during a large page.** The search from before the page is kept until the page is judged: 113 MB live for a page of 50,000 new transitions instead of 0.5, and 3 MB for pages of 1,000. Replays keep nothing more.

## 2. How it works

It is CA26H's opening, with its credit for replays and its allowance for new transitions. A caller sends each event with an admission function, and may choose both by all that it was told so far.

| Event | What happens | The search afterwards |
| --- | --- | --- |
| A page that is admitted | passed on as CA26H gives it | goes on |
| A page that is vetoed | the caller hears `vetoed`; the new transitions are charged | the one from before the page |
| Work or a move | as in CA26H; it isn't judged | goes on |

The function sees all that the page would show: its answers, the number, and whether the search, the quota or the allowance ended it.

## 3. What is proved

For every client of `Saved.Opening`, query, text, store, both numbers, and every caller.

| Statement | Name in `CA28I.Right` |
| --- | --- |
| **Work.** All new transitions, vetoed pages included, and the allowance left are the allowance given | `attempted-is` |
| Replays and new transitions together never exceed the credit and the allowance. Each of the two balances adds up | `never-more`, `both-accounts` |
| New transitions are those of admitted pages and those of vetoed ones, and the number goes on by the first only | `sent-or-lost`, `number-is` |
| Vetoed pages that did any work are at most as many as the allowance | `few-vetoes` |
| **Return.** A veto leaves the search and its text as they were, and makes no replay | `veto-keeps` |
| After any sequence of events and vetoes, the search, its charges for replays and its text are those of CA24O's opening on the admitted events alone, each page with the quota that was left then | `resumed`, `same-text` |
| The admitted pages are those of one search that never stopped. They have no gap, and no answer comes twice | `one-search` |
| After vetoes in a row, what follows is answered as if there had been none, if what is left covers it | `as-if-none` |
| If everything is admitted, it is CA26H's opening | `always` |

The condition in the last but one is needed. A veto can't change an answer, but it can use up what the next page needs (section 4, `one-less`).

## 4. Small cases

`Controls`, with all that is seen written by hand. The search has 9 transitions, with answers after 3 and 8.

| Case | What is seen |
| --- | --- |
| A page with an answer is vetoed, and asked for again | the same answer; also after a move to the other store (`after-a-yield`, all pairs of stores) |
| The vetoed page uses the whole allowance | the next page is `out-of-pages` with nothing, and the text is the one from before (`exact-quota`) |
| Allowance for both pages, and one less | the answer comes (`one-more`); the page is stopped one short of it (`one-less`) |
| Nothing left from the beginning | pages can be vetoed at no cost, and nothing changes (`none-left`) |
| The last page of the search is vetoed | the search isn't over, its text is for 8, and the page comes again (`final-page`, `final-again`) |
| A caller that asks for more after each veto | vetoed at quotas 1 and 2, admitted at 3 (`looking`) |
| A page during a replay | it makes nothing, and a veto doesn't disturb the replay (`during-replay`) |

**Checks that must fail,** each with an accepted twin in the same file:

- `PaidBack`: the client that pays vetoed pages back, claimed to stop at its allowance.
- `AnswerLost`: the client that goes on after a vetoed page, claimed to give the answer again.
- `FreeVeto`: the page after a veto, claimed with an allowance that is one too small.

## 5. The compiled client

`run.py check` compares it with a second model, on Saved's coin queries. No proof is compiled in.

- **Texts.** 17,856 runs print what is expected. Half of them are CA26H's opening on the admitted events alone, with an allowance for just these: it gives the same pages and the same text. In 1,350 runs the last unit of the allowance was spent and a page vetoed.
- **All answers.** 348 openings, each on the last text of the one before, with 984 vetoes at random, gave all answers of 144 searches in order. The client that goes on after a veto gave others in 29 of them; many of the searches are very small.

**Transitions as GHC counts them,** the same for all pairs of stores. The search has 126.

| What is done | Allowance | A vetoed page is | Made again | New | Of them vetoed | Counted by GHC | Text for |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| From 40, a page of 20 vetoed, and again | 60 | charged | 40 | 40 | 20 | 80 | 60 |
| | 30 | charged | 40 | 30 | 20 | 70 | 50 |
| | 30 | paid back (wrong) | 40 | 40 | 20 | 80 | 60 |
| The first, with a move between | 60 | charged | 80 | 40 | 20 | 120 | 60 |
| Six pages of 20 from 0, all vetoed | 50 | charged | 0 | 50 | 50 | 50 | 0 |
| | 50 | paid back (wrong) | 0 | 120 | 120 | 120 | 0 |
| The last page of 5 vetoed, and again | 10 | charged | 121 | 10 | 5 | 131 | 126 |

**Time.** GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else running, one process for each run, whose start takes 4 ms (3 to 4). "Most live" is from a separate run in which every collection sees all live data. All clients print by the same function. This is for lists, after a replay of 56,811 transitions. The compressed store and all samples are in [`agda/ca28i/recorded/`](../../agda/ca28i/recorded).

| New work | Client | Median ms (range) | Allocated MB | Most live MB |
| --- | --- | ---: | ---: | ---: |
| 5,000 pages of 1 answer | CA26H, not judged | 391 (323 to 425) | 914 | 1.2 |
| | all admitted | 386 (328 to 406) | 914 | 1.2 |
| | all vetoed | 423 (366 to 429) | 795 | 1.2 |
| 50 pages of 1,000 transitions | CA26H, not judged | 612 (509 to 634) | 989 | 0.5 |
| | all admitted | 670 (651 to 682) | 989 | 3.2 |
| | all vetoed | 502 (451 to 534) | 611 | 3.2 |
| A page of 50,000 transitions | CA26H, not judged | 615 (546 to 635) | 989 | 0.5 |
| | all admitted | 946 (942 to 983) | 989 | 113 |
| | all vetoed | 970 (902 to 998) | 989 | 113 |

- **Judging costs nothing in allocation.** The time of a large page grows by half with the same allocation, most likely because the collector copies the search that is kept.
- **Vetoed pages of 1,000 are cheaper than admitted ones** here only because they are the same page 50 times, from the same place.

## 6. Limits

- **A veto of a page that made nothing is free,** so their number isn't bounded, only their work. Whoever needs that must limit the events.
- **The bound is on transitions,** not on time or memory. A page is built whole before it is judged, however long it is.
- **Nothing here is a format.** The admission function is an Agda function in the same program. How a caller elsewhere would say no, and what its reply costs, isn't treated.
- One opening. Many openings with common numbers aren't treated.
- Finite trees and steps of one. The proofs are about the Agda functions. That the compiled client does just this work is a test.

## 7. Recommendation

1. Where pages are ever judged after they are made, charge what they tried, and go back to the search from before.
2. Keep judged pages small, up to about 1,000 transitions.
3. Nothing of Saved needs to change for this, and nothing is proposed for it here.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca28i/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 7d2ed620e4f2d8f172b2ced959d7d703ca1903de`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca28i/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=7d2ed620e4f2d8f172b2ced959d7d703ca1903de agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request.
