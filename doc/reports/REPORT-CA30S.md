# Report: step CA30S (large pages and kept sums at one desk of saved searches)

27 December 2026 · Claude for Timothy Barbour · Brief CA30S in `doc/TASK-AGDA-CA30.md` (#1203) · Trace [`doc/trace/CA30S.md`](../trace/CA30S.md) · Base `8171999636a5b5fc09b40614c4ffded8a405bb35` · Sources [`agda/clients/CA30S/`](../../agda/clients/CA30S), [`agda/test/refused/CA30S/`](../../agda/test/refused/CA30S), [`agda/ca30s/`](../../agda/ca30s)

## 1. Answer

**The two fit together, and both gains stay.** CA30M lets a large page go without the old search. CA30L keeps the sums of what is owed instead of scanning all open searches. Here are 100 open searches, one page of 50,000 transitions, and 1,000 pages of one:

| Desk | Median ms | Most live MB |
| --- | ---: | ---: |
| CA30M, which scans | 3,526 | 5.7 |
| CA30L, which keeps the old search | 752 | 152.6 |
| Both | 492 | 5.7 |

**It says, sends and charges exactly what CA30M's desk does.** That is proved for every caller, all limits, both ways to deal with a lack of credit, and every way of writing. So CA30M's theorems hold here, and the last frames always come.

**The price is a third part for each page.** With one open search and pages of one transition, 1,000 pages take 55 ms instead of 42.

**I recommend this desk where searches share a room and a credit.** For one search with small pages CA29K's is as good.

## 2. How it works

Before the page of a search at T that is ready, with T free:

1. The part of that search is taken out of both sums.
2. The desk to come back to is made, as at CA30M. The search is suspended there, and T is set aside.
3. Its own two sums are worked out: the search's part as it is there is put in. The room owed is the same as before, and the replays set aside are T more.
4. The page is made. If it fits, the part of the search at its new number is put in. If not, the notice is sent, and the desk of step 2 goes on with the sums of step 3.

All other commands are served as at CA30L's desk.

## 3. What is proved

| Statement | Name in `CA30S.Right` |
| --- | --- |
| Each command is served as at CA30M's desk, and afterwards both sums agree with a scan. That includes a page that isn't sent, after which the search has to be replayed | `as-scanned` |
| All lines, with what is sent and charged, are those of CA30M's desk | `same-lines` |
| After every command, after the first word at the end, and after every last frame, the sums are those of a scan | `books-right` |
| What is sent fits into the room, and replays, new work and symbols read into their limits | `limits`, from CA30M |

The desk to come back to is the one after a move, so CA30L's theorem for a move gives its sums. **Not proved:** time and live data.

## 4. Small cases

`Controls` has all that is said, and all sums, written by hand, most for all pairs of stores.

| Case | What is seen |
| --- | --- |
| The commands end with a page that is one symbol too long | the sums go back with 8 more set aside, and the 8 are replayed for the last frame (`at-the-cap`) |
| The same with one credit less | the old search and the old sums stay, or the page is declined (`one-too-few`, `one-too-few-declined`) |
| Both searches in turn, with a page one symbol too long, its replay, and a shorter page | every reply and every last frame, with the room used to the last symbol (`turns`) |
| The same with one symbol more | the long page is sent, and the last frames come at once (`turns-longer`) |
| The room ends right after the notice | `room-ends` |

**Checks that must fail,** each with an accepted twin in the same file:

- `Forgotten`: a desk that goes back to the sums from before the page. It has forgotten the replay.
- `Ahead`: a desk that goes on with the sums that the page would have led to. It stops too early.
- `OneShort`: a page that is one symbol too long, offered as one that fits.

## 5. The compiled client

`run.py check` compares the client with a second model on Saved's coin queries. No proof is compiled in.

- **Replies and sums.** 12,776 runs of 180 random callers print what is expected, for both ways without credit, and so does CA30M's desk, asked beside it. All 35,864 pairs of sums are those of a scan. In 328 runs a search was replayed and went on after a page that wasn't sent, and in 296 one was replayed for the last frame.
- **All answers.** In 120 pairs of searches, stored whenever a limit ended the run and opened again by a new process, all answers came, each once, with 126 notices and 187 declined pages.
- **The wrong desks.** Of 227 runs with such a page, 182 had other sums if the replay is forgotten, and 43 sent something else if the sums are those of the page.

**What the accounting costs, as GHC counts it.** Some searches are opened at 20 and replayed. Then come 16 small pages in turn, a long page that isn't sent, a replay, a closing, and the long page again. The model says the numbers for this desk beforehand.

| Open searches | Commands | Parts worked out, CA30M | Parts, here | Transitions, either desk |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 22 | 34 | 46 | 65 |
| 4 | 28 | 168 | 60 | 142 |
| 16 | 52 | 1,056 | 96 | 376 |

**Time and memory.** GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 4 ms. This is for lists. The compressed store and all samples are in [`agda/ca30s/recorded/`](../../agda/ca30s/recorded).

| What is done | Desk | Median ms (range) | Allocated MB | Most live MB |
| --- | --- | ---: | ---: | ---: |
| one open, and 1,000 pages of 1 | CA30M, scans | 42 (41 to 43) | 110 | 0.3 |
|  | CA30L, keeps the old search | 41 (40 to 44) | 109 | 0.3 |
|  | both | 55 (54 to 88) | 153 | 0.3 |
| 100 open, and 1,000 pages of 1 | CA30M, scans | 3,155 (3,131 to 3,187) | 11,010 | 5.3 |
|  | CA30L, keeps the old search | 97 (96 to 114) | 240 | 5.3 |
|  | both | 113 (111 to 140) | 293 | 5.3 |
| a page of 50,000 that isn't sent, and the end | CA30M, scans | 1,008 (997 to 1,014) | 1,557 | 0.5 |
|  | CA30L, keeps the old search | 991 (976 to 1,019) | 979 | 112.9 |
|  | both | 1,008 (996 to 1,017) | 1,557 | 0.5 |
| 100 open, a page of 50,000, and 1,000 of 1 | CA30M, scans | 3,526 (3,513 to 3,551) | 11,522 | 5.7 |
|  | CA30L, keeps the old search | 752 (746 to 865) | 766 | 152.6 |
|  | both | 492 (489 to 503) | 819 | 5.7 |

"Most live" is from a separate run in which the collector works very often. For runs that allocate over 1 GB it worked every 4 MB, since otherwise they would take minutes.

## 6. Limits

- A name is still found by going through the table.
- Three parts are worked out for the page of a ready search, two for another command. The third could be had by adding T to one sum. That needs one more theorem.
- What CA30M says of its desk is true here: the credit for a replay has to be free before a page, and T grows.
- One family of queries, and one compiler.

## 7. Recommendation

1. If saved searches are ever offered at a shared desk, take this one. Whether to offer it is Tim's decision, and nothing in Saved is changed here.
2. No further step is needed for its accounting.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca30s/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 8171999636a5b5fc09b40614c4ffded8a405bb35`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca30s/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=8171999636a5b5fc09b40614c4ffded8a405bb35 agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request.
