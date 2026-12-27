# Report: step CA30M (large pages at a desk of many saved searches, without the old search)

27 December 2026 · Claude for Timothy Barbour · Brief CA30M in `doc/TASK-AGDA-CA30.md` (#1203) · Trace [`doc/trace/CA30M.md`](../trace/CA30M.md) · Base `087b1f369ed54d39dcb70968ec6951830119a4de` · Sources [`agda/clients/CA30M/`](../../agda/clients/CA30M), [`agda/test/refused/CA30M/`](../../agda/test/refused/CA30M), [`agda/ca30m/`](../../agda/ca30m)

## 1. Answer

**It works at the shared desk too.** A page of 50,000 transitions needs 0.5 MB live instead of CA29K's 113 MB, whether it is sent or not. The page is still sent as a whole or not at all, all that was tried is charged, and every open search still has its last frame.

**The price is credit that has to be free, and not only given.** Before the page the desk sets aside one replay of the search, up to its number T. If the page isn't sent, the search is suspended, and that replay brings it back. If it is sent, the T are free again.

**One reservation is enough for both the way back and the last replay.** The brief asks for two. They are never due together: until the replay is made, it is what the last frame needs, and after it the last frame needs none. A second one would only refuse pages that are safe.

**With less than T free there are two ways,** and a client chooses one:

| | The old search is kept (`keep-it`) | The page is declined (`refuse-it`) |
| --- | --- | --- |
| Reply | CA29K's | `declined T C`, with no work done |
| Live, page of 50,000 | 113 MB | 0.5 MB |

**I recommend `keep-it`,** since no page is refused that CA29K's desk would make, and `refuse-it` where the memory has to be bounded.

## 2. How it works

A command that isn't a page of a ready search is served by CA29K's desk as it is. For such a page, of a search at T with C free:

1. If C < T, one of the two ways above.
2. Else the desk to come back to is made, whole, before the page. It is the desk after a move of this search to its own store. T is set aside there, and the search is at T and suspended.
3. The page is made. Nothing holds the old search any more.
4. If the reply fits beside all last frames, all is as at CA29K's desk. If not, the notice is sent, and the desk of step 2 pays for the new transitions.

What is set aside for other searches isn't free, so it is never used. In the same way nobody can use what is set aside here.

## 3. What is proved

For every client of `Saved.Opening`, every caller, both stores, all limits, both ways without credit, and every way of writing.

| Statement | Name in `CA30M.Right` |
| --- | --- |
| Each command is served as at CA29K's desk but for two cases: a page that is withheld after its replay was set aside, and a page that is declined | `followed` |
| With `keep-it`, the reply to each command, its charges and the room left are always CA29K's | `same-reply` |
| The replay is taken from what is free. The other searches keep what is set aside for them, and what the last frames need is the same | `move-pays`, `Paid-first`, `same-owed` |
| After a withheld page every search is at the number where it was | `stays-put` |
| Credit, allowance and input add up after any commands: replays made, what is set aside and what is free are the credit given. New transitions of withheld pages are in the sum | `balances` |
| What is sent fits into the room, and replays, new work and symbols read into their limits | `within-room`, `limits` |
| When the commands or the room run out, each open search has its last frame | `recovered` |
| The answers of a page that is sent are those from its number on, of the search that never stopped, also after a replay | `pages-right` |

`same-reply` is about one command from the same desk. Later replies can differ, since the search may first have to be replayed.

**Not proved:** what is live. That is measured.

## 4. Small cases

`Controls` has all that is said written by hand, for all pairs of stores. Two searches are open, at 8 and 6, and the notice is for the last command.

| Case | What is seen |
| --- | --- |
| The page is one symbol too long, with 8 free | a notice, and the first search is replayed at the end (`at-the-cap`) |
| The same with 7 free | the old search is kept and nothing is replayed, or the page is declined (`one-too-few`, `one-too-few-declined`) |
| 7 free, and 6 set aside for the second search | they aren't used for the first, though 13 would do (`not-from-others`). With 8 free both replays are made at the end (`both-at-the-end`) |
| One symbol more of room | the page is sent, and all is as at CA29K's desk (`fits`, `fits-as`) |
| A replay after the notice | the next page begins with the first answer of the one that wasn't sent (`goes-on`) |
| The room ends right after the notice | the last frames come at once, with the replay (`room-ends`) |
| The second search wants to move after the notice | declined, as nothing is free (`nothing-lent`) |

**Checks that must fail,** each with an accepted twin in the same file:

- `OneTooFew`: a page that lacks one of the credit, offered as one that is replayed at the end.
- `NoReplay`: a page that wasn't sent, offered with a last text that costs no replay.
- `Lent`: a desk that lends what the replay needs. It replays 28 with a credit of 22.

## 5. The compiled client

`run.py check` compares the client with a second model on Saved's coin queries. No proof is compiled in.

- **Texts.** 23,702 runs of 400 random callers print what is expected, for both ways and for CA29K's desk, and none prints more than its room. In 941 a page wasn't sent and all symbols are CA29K's, as the search was only replayed later or at the end. In 370 they differ.
- **All answers.** Searches were stored whenever a limit ended the run, and opened again from the last frames by a new process. In 120 pairs of searches all answers came, each once, with 126 notices and 187 declined pages.
- **The wrong desk** that lends what a replay needs replays more than the credit in 382 of 382 runs made for it.

**Transitions as GHC counts them,** the same for all pairs of stores. Two searches are opened at 40 and 60 and replayed, and then comes a page of 40 of the first. All agree with the printed sums.

| What is done | Desk | Credit | Made again | New | Counted by GHC |
| --- | --- | ---: | ---: | ---: | ---: |
| The page is sent | all three | 140 | 100 | 40 | 140 |
| It isn't, and there are no more commands | CA29K | 140 | 100 | 40 | 140 |
| | CA30M, both ways | 140 | 140 | 40 | 180 |
| The same with one credit less | CA29K, `keep-it` | 139 | 100 | 40 | 140 |
| | `refuse-it` | 139 | 100 | 0 | 100 |
| It isn't, then a replay and a page of 1 | CA29K | 180 | 100 | 41 | 141 |
| | CA30M, both ways | 180 | 180 | 41 | 221 |
| It isn't, and the other search moves | CA29K | 200 | 160 | 40 | 200 |
| | CA30M, both ways | 200 | 200 | 40 | 240 |

**Time and memory.** GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 4 ms (4 to 5). "Most live" is from a separate run in which every collection sees all live data. Each run first opens a search at 56,811 and replays it. This is for lists. The compressed store, more loads and all samples are in [`agda/ca30m/recorded/`](../../agda/ca30m/recorded).

| What is done | Desk | Median ms (range) | Allocated MB | Most live MB |
| --- | --- | ---: | ---: | ---: |
| A page of 50,000, sent | CA29K | 1,026 (994 to 1,223) | 979 | 116.0 |
|  | `keep-it` | 685 (680 to 816) | 979 | 0.5 |
|  | `refuse-it` | 683 (680 to 735) | 979 | 0.5 |
| The same, not sent, and the replay at the end | CA29K | 1,009 (988 to 1,080) | 979 | 112.9 |
|  | `keep-it` | 1,014 (1,005 to 1,054) | 1,557 | 0.5 |
|  | `refuse-it` | 1,056 (1,032 to 1,367) | 1,557 | 0.5 |
| The same with one credit less | CA29K | 1,067 (1,003 to 1,475) | 979 | 112.9 |
|  | `keep-it` | 1,022 (991 to 1,131) | 979 | 112.9 |
|  | `refuse-it` | 350 (343 to 369) | 578 | 0.5 |
| Not sent, a replay, and a page of 1 | CA29K | 1,006 (991 to 1,249) | 979 | 115.9 |
|  | `keep-it` | 1,060 (999 to 1,480) | 1,557 | 0.5 |
|  | `refuse-it` | 1,027 (1,001 to 1,064) | 1,557 | 0.5 |
| Five open, and a page of 50,000, sent | CA29K | 2,510 (2,418 to 2,550) | 3,295 | 117.2 |
|  | `keep-it` | 2,197 (2,122 to 3,239) | 3,295 | 2.0 |
|  | `refuse-it` | 2,237 (2,149 to 2,597) | 3,295 | 2.0 |
| 5,000 pages of 1 | CA29K | 579 (557 to 852) | 1,114 | 1.3 |
|  | `keep-it` | 562 (554 to 859) | 1,118 | 1.3 |
|  | `refuse-it` | 581 (554 to 785) | 1,118 | 1.3 |

- **On success the page is a third faster,** since the collector has nothing old to copy. With compressed stores it is nearly twice as fast.
- **On failure the replay costs about what the collector saves.** The time is CA29K's, with 60% more allocated.
- **Small pages** cost the same as before.

## 6. What changes for a caller

- After a notice for a page the search can be suspended. The next page then needs a replay first, or the caller moves on to other searches and leaves it. Its last frame is the same.
- A move or an opening after that notice can be declined that CA29K's desk would allow, since T more are set aside.
- As a search goes on, T grows, and so does what has to be free for the next page. Nothing of it is spent while pages are sent.

## 7. Limits

- What is live was measured with one compiler and one family of queries.
- The answers of a page stay live until it is sent or withheld. The room doesn't bound them.
- What is owed is still computed for all open searches at each command. CA30L is about that.
- Nothing is promised about fairness. A search that is served first may use what is free.

## 8. Recommendation

1. Use these pages at a shared desk that has large pages, with `keep-it` unless memory must be bounded.
2. Give the desk a credit of all numbers, and one more of the largest number that a large page may start from. For each notice add its replay.
3. Join it with CA30L's sums as CA30S, once both have landed. The desk to come back to has the same frames owed, and T more set aside.
4. Nothing in Saved needs to change.

## 9. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca30m/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 087b1f369ed54d39dcb70968ec6951830119a4de`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca30m/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=087b1f369ed54d39dcb70968ec6951830119a4de agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request. `check` was run as a whole once. After it only the credit of two loads of part 4 was raised, and that part was run again.
