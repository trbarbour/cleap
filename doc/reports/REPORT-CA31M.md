# Report: step CA31M (saved searches in turn at a shared desk, and one part less to work out)

28 December 2026 · Claude for Timothy Barbour · Brief CA31M in `doc/TASK-AGDA-CA31.md` (#1259) · Trace [`doc/trace/CA31M.md`](../trace/CA31M.md) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` · Sources [`agda/clients/CA31M/`](../../agda/clients/CA31M), [`agda/test/refused/CA31M/`](../../agda/test/refused/CA31M), [`agda/ca31m/`](../../agda/ca31m)

## 1. Answer

**The third calculation can go.** Before the page of a ready search at number T, CA30S works out that search's part of what is owed a third time. Adding T to the replays that are set aside gives the same sums. That is proved with no assumption on the desk.

**All replies, charges, sums and last frames are CA30S's.** That is proved for every caller, all limits and both ways to deal with a lack of credit.

**Small pages cost a quarter less.** With one open search, 1,000 pages of one transition take 42 ms instead of 55. That is what CA30M and CA30L take alone, so the price of joining them is gone. For large pages the difference is within the noise.

**A growing T stops a search in the end.** A page needs T free. T grows, and the credit that is left, free or set aside, never does. If half of a search's transitions are free, pages of one get to about half of it, and no further (section 6).

**I recommend this desk instead of CA30S's,** if saved searches are ever offered at a shared desk.

## 2. How it works

If a page isn't sent, the desk goes back to where the search is suspended at T and has to be replayed.

- **Room.** The last frame of the search is the same as before the page. So the room owed is the same.
- **Replays.** T more is set aside. Nothing else changes.

So the sums to come back to are those from before the page, with T added to the replays. The search's own part has to be in them. Without it, its last frame would be forgotten. At most two parts are worked out for any command.

## 3. What is proved

| Statement | Name in `CA31M.Right` |
| --- | --- |
| After a move of a ready search, with T free, a scan gives the sums from before and T more replays | `moving-adds` |
| Each command has the reply, charge, desk and sums of CA30S's desk, if the sums agree with a scan. They do at the start and after every command | `as-joined` |
| All lines and all sums are CA30S's, up to the last frames | `same-lines`, `same-books` |
| What is sent fits into the room, and replays, new work and symbols read into their limits | `limits`, from CA30S |
| With less than T free, nothing is set aside. With T it is | `short-at`, `paid-at` |
| After a page that isn't sent, T is set aside once, and taken from what is free | `set-aside-once` |
| Another page of that search sets nothing aside before it is replayed | `not-again` |
| If T is more than all credit left, free or set aside, no page of a search from T on is ever paid for again | `for-good` |

"Paid for" means that the desk can come back. Without that, CA30M's two ways remain: keep the old search, or decline the page. **Not proved:** time and live data.

## 4. Small cases

`Controls` has three searches, at 8, 6 and 0. Small pages go round, and a large one of the first search comes between them. All replies and sums are written by hand, most for all pairs of stores.

| Case | What is seen |
| --- | --- |
| 8 free, the page too long, and the commands end right after the notice | 8 are set aside, and replayed for the last frame (`at-the-number`, `not-declined`) |
| 7 free | the old search is kept, or the page is declined (`one-too-few`, `one-too-few-declined`) |
| Room for one symbol more | the page is sent, and the 8 are free again (`sent`) |
| Another page of the same search right after the notice | no more is set aside (`again`) |
| 8 free all the time | a page from 8 is paid, and the next one, from 15, isn't (`outgrown`) |
| 15 free, and 14 | the page from 15 is paid, or not (`still-covered`, `just-outgrown`) |

**Checks that must fail,** each with an accepted twin in the same file:

- `Twice`: T is added twice. 16 are set aside instead of 8.
- `OneLess`: a page at 8 with 7 free, offered as one that is made.
- `OntoRest`: T is added to the sums without the search. That desk sends 173 symbols into a room for 171.

## 5. The compiled client

`run.py check` compares the client with the models of CA30M and CA30S on Saved's coin queries. No proof is compiled in.

- **Replies and sums.** 21,504 runs print what is expected, from 150 callers with small pages between large ones and 150 like CA30S's. CA30S's desk, asked beside it, prints the same. All 101,071 pairs of sums are those of a scan.
- **At the limits.** In 125 runs the notice is the last reply. In 125, one symbol more has the page sent. In 126, one credit less has it kept or declined. In 394, two pages weren't sent.
- **All answers.** Three searches were stored whenever a limit ended the run, and opened again by a new process. In 32 such chains of 332 runs all answers came, each once, with 140 notices and 260 declined pages.
- **The wrong desks.** Of 932 runs with such a page, 927 have other sums if T is added twice. In the other five T is 0. If the last frame is forgotten, 531 send something else.

**What the accounting costs, as GHC counts it.** The runs are those of CA30S's report. Exactly one part less is worked out for each page of a ready search.

| Open searches | Commands | Parts worked out, CA30S | Parts, here | Transitions, either desk |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 22 | 46 | 33 | 65 |
| 4 | 28 | 60 | 44 | 142 |
| 16 | 52 | 96 | 80 | 376 |

**Time and memory.** GHC with its usual optimisation, seven interleaved rounds after a warm-up, one process for each run, whose start takes 4 ms. This is for lists. The compressed store and all samples are in [`agda/ca31m/recorded/`](../../agda/ca31m/recorded).

| What is done | Desk | Median ms (range) | Allocated MB | Most live MB |
| --- | --- | ---: | ---: | ---: |
| one open, and 1,000 pages of 1 | CA30S | 55 (55 to 56) | 153 | 0.3 |
|  | here | 42 (41 to 43) | 110 | 0.3 |
| 100 open, and 1,000 pages of 1 | CA30S | 113 (111 to 115) | 293 | 5.3 |
|  | here | 99 (95 to 107) | 242 | 5.3 |
| a page of 50,000 that isn't sent, and the end | CA30S | 998 (957 to 1,082) | 1,557 | 0.5 |
|  | here | 1,001 (954 to 1,076) | 1,557 | 0.5 |
| eight open, small pages in turn, and two of 50,000 between them | CA30S | 1,148 (1,096 to 1,200) | 1,518 | 1.1 |
|  | here | 1,118 (1,107 to 1,167) | 1,454 | 1.1 |

"Most live" is from a separate run in which the collector works very often. For runs that allocate over 1 GB it worked every 4 MB, since otherwise they would take minutes. One Agda check of ours was ending while the measurement began. The rounds are interleaved, so it would have met both desks alike.

## 6. How often a growing T forces a decline

Three searches of 126 transitions are opened at 12. They go on in turn, each until it is over or a page is declined. Enough credit for the first replays is given beside the credit that stays free. The client gave these numbers, and the rule "declined if and only if T is more than what is free" gave them before.

| Free, as part of a search | Pages of 1: sent, of 342 | Pages of 10: sent, of 36 | Pages of 50: sent, of 9 |
| ---: | ---: | ---: | ---: |
| 10% (12) | 3 | 3 | 3 |
| 25% (31) | 60 | 6 | 3 |
| 50% (63) | 156 | 18 | 6 |
| 75% (94) | 249 | 27 | 6 |
| 100% (126) | 342 | 36 | 9 |

Each search has at most one decline here, because its caller stops then. A caller that asks again is declined each time. Larger pages get further with the same credit, because only the number at the start of a page counts. With 12 free, pages of 50 reach 62, and pages of 1 reach 13.

**So the free credit that a caller needs is the length of its longest search,** less its last page. More open searches need no more of it, as long as their pages are sent.

## 7. Limits

- A name is still found by going through the table.
- A search that has outgrown the credit can go on only at a new desk with more credit, or with CA30M's other way, which keeps the old search in memory.
- One family of queries, and one compiler.

## 8. Recommendation

1. Take this desk in place of CA30S's, if saved searches are offered at a shared desk. Whether to offer them is Tim's decision. Nothing in Saved is changed here.
2. No further step is needed for its accounting.

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca31m/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base c0e7d49f9158c8249a417565d5e62a1fa2ca18a7`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca31m/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=c0e7d49f9158c8249a417565d5e62a1fa2ca18a7 agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request.
