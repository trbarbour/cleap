# Report: step CA30L (sums of what is owed that are kept, and not scanned)

27 December 2026 · Claude for Timothy Barbour · Brief CA30L in `doc/TASK-AGDA-CA30.md` (#1203) · Trace [`doc/trace/CA30L.md`](../trace/CA30L.md) · Base `087b1f369ed54d39dcb70968ec6951830119a4de` · Sources [`agda/clients/CA30L/`](../../agda/clients/CA30L), [`agda/test/refused/CA30L/`](../../agda/test/refused/CA30L), [`agda/ca30l/`](../../agda/ca30l)

## 1. Answer

**The scan can go, and nobody outside can tell.** CA29K's desk works out what every open search needs for its last frame, twice for each command. This desk keeps two sums: the room owed for all last frames, and the replays set aside. A command changes one search, so only its part is taken out before and put back after.

**It says, sends and charges exactly what CA29K's desk does.** That is proved for every caller, all limits and every way of writing, with no assumption about the desk. So all theorems of CA29K hold for it.

**It pays from about ten open searches on.**

| Open searches, and 1,000 pages of 1 | Scanned (CA29K), ms | Sums kept, ms |
| --- | ---: | ---: |
| 1 | 58 | 43 |
| 10 | 397 | 73 |
| 100 | 4,629 | 117 |

With one search the ranges overlap, and nothing is gained or lost.

**I recommend these sums for any desk with more than a few searches.**

## 2. How it works

| Command | The room owed, and the replays set aside |
| --- | --- |
| A page, a replay, a move | The part of that search is taken out before, and put in again after |
| Closing | Its part is taken out |
| An opening | Its part is put in, if it was opened. A text that is refused, unfunded or without a slot changes nothing |
| A page or an opening that is withheld | Both sums are those from before the command |
| A move or a replay whose word is withheld | It has taken place, so the new sums stay |
| A text that is asked for, or a name that nobody has | Nothing changes |

Whether a command can be taken, and whether its reply fits, is then one comparison each.

**Both sums are worked out at once,** before anything is made and again after. A sum that waits would hold the table, and in it an old search of any size.

## 3. What is proved

| Statement | Name in `CA30L.Right` |
| --- | --- |
| For every command: the part taken out before, and put in after, gives what a scan gives then | `step-right` |
| Each command is served as at CA29K's desk, and both sums agree with a scan afterwards. That includes refused openings and what is withheld | `as-scanned` |
| All lines, with what is sent and charged, are those of CA29K's desk | `same-lines` |
| After every command, after the first word at the end, and after every last frame, the sums are those of a scan | `books-right` |
| When all is delivered nothing is owed | `ends-at-zero` |

The scan is CA29K's own `owed` and CA26Q's own `aside`. How often a part is worked out, and the time, are measured and not proved.

## 4. Small cases

`Controls` has all sums, and what is said, written by hand.

| Case | What is seen |
| --- | --- |
| A text that grows by one symbol, from 8 to 12, with one more left than the old sum | the page is sent, the sum is one more, and all of the room is used (`grows`) |
| The same with just the old sum left | the page is withheld, and the sums are the old ones (`grows-short`) |
| No text, a text for more than is free, no slot, a closed name | nothing changes (`refused-texts`) |
| A second opening without room | the old sums, and after a closing the next one is opened (`withheld-opening`, `returned`) |
| Two searches in turn, with a withheld page, a move and the end of the commands | `turns` |
| The room ends first | `room-ends` |

**Checks that must fail,** each with an accepted twin in the same file:

- `Unnoticed`: a desk that doesn't notice that a text grows. It sends one symbol more than the room.
- `Unreturned`: a desk that doesn't come back to the old sums. It stops too early.
- `OldSum`: the sums from before a page, offered as those after it.

## 5. The compiled client

`run.py check` compares the client with a second model on Saved's coin queries. No proof is compiled in.

- **Replies.** 10,112 runs of 220 random callers print what is expected, and so does CA29K's desk, asked beside it. The model computes the sums of each desk from all its searches, and all 24,303 pairs that the client printed are those.
- **The wrong desks.** Without noticing growth, 71 of 2,458 runs sent more than the room. Without coming back to the old sums, 1,164 sent something else than the right desk.

**What the accounting costs, as GHC counts it.** Some searches are opened at 20 and replayed, and then come 32 pages of one transition in turn, a move, an unknown name, a text that is refused and a closing. The model says each of these numbers beforehand.

| Open searches | Commands | Parts worked out, CA29K | Parts, sums kept | Steps to find a name for these | Steps for the commands themselves, either desk |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 39 | 74 | 70 | 74 | 72 |
| 4 | 45 | 329 | 79 | 194 | 186 |
| 16 | 69 | 1,709 | 115 | 674 | 642 |

**A part is worked out at most twice for a command,** however many searches are open. The name is still looked for from one search to the next, and about twice as often as before. Such a step only compares two numbers, and a part writes the whole text of a search.

**Time and memory.** GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 5 ms. Each search is opened at 100 and replayed. This is for lists. The compressed store and all samples are in [`agda/ca30l/recorded/`](../../agda/ca30l/recorded).

| What is done | Desk | Median ms (range) | Allocated MB | Most live MB |
| --- | --- | ---: | ---: | ---: |
| 1 open | CA29K | 6 (5 to 7) | 1 | 0.1 |
|  | sums kept | 6 (5 to 6) | 1 | 0.1 |
| 10 open | CA29K | 15 (11 to 17) | 20 | 0.6 |
|  | sums kept | 12 (9 to 13) | 12 | 0.6 |
| 100 open | CA29K | 319 (308 to 493) | 1,029 | 5.0 |
|  | sums kept | 52 (39 to 53) | 118 | 5.0 |
| 300 open | CA29K | 2,913 (2,464 to 4,278) | 8,641 | 15.0 |
|  | sums kept | 126 (120 to 169) | 356 | 15.0 |
| 1 open, and 1,000 pages of 1 | CA29K | 58 (43 to 70) | 108 | 0.3 |
|  | sums kept | 43 (42 to 64) | 109 | 0.3 |
| 10 open, and 1,000 pages of 1 | CA29K | 397 (285 to 455) | 912 | 0.8 |
|  | sums kept | 73 (50 to 79) | 120 | 0.8 |
| 100 open, and 1,000 pages of 1 | CA29K | 4,629 (3,241 to 5,297) | 11,110 | 5.4 |
|  | sums kept | 117 (101 to 159) | 242 | 5.4 |

"Most live" is from a separate run in which the collector works very often. For runs that allocate over 1 GB it worked every 4 MB, since otherwise they would take minutes.

## 6. Limits

- Finding a name still costs steps for each open search. With 100 open that isn't seen in the time. A table with keys would be another step.
- Numbers were small here, so that the accounting is what is measured. With large pages it was never the main cost.
- One family of queries, and one compiler.
- The desk still keeps the old search during a page. CA30M is about that, and nothing of it is used here.

## 7. Recommendation

1. Use these sums where many searches share a desk.
2. In CA30S, let CA30M's desk to come back to have its own two sums, worked out before the page: the same room, and T more set aside.
3. Nothing in Saved needs to change.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca30l/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 087b1f369ed54d39dcb70968ec6951830119a4de`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca30l/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=087b1f369ed54d39dcb70968ec6951830119a4de agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request.
