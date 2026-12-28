# Report: step CA32M (a declined search goes on at a second desk)

28 December 2026 · Claude for Timothy Barbour · Brief CA32M in `doc/TASK-AGDA-CA32.md` (#1315) · Trace [`doc/trace/CA32M.md`](../trace/CA32M.md) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` · Sources [`agda/clients/CA32M/`](../../agda/clients/CA32M), [`agda/test/refused/CA32M/`](../../agda/test/refused/CA32M), [`agda/ca32m/`](../../agda/ca32m)

## 1. Answer

**A search that was declined can go on at a second desk, and nothing is lost.** The last frame of the first desk has the text of the search at its number T. A second desk with a budget of its own opens that text and makes the T transitions again. From there it says just what a search that never stopped says: the same answers in the same order, the same numbers and the same status.

**A credit of T isn't enough at a desk that declines pages.** The replay spends T. Then the first page is declined again, because it needs T free once more. What is needed is **T for the replay, and the number at which the last page begins, free after it.** For one page that is 2 T. At a desk that keeps the old search instead, T is enough.

**Asking again at the same desk never helps,** however often it is done, whatever the pages are, and however much room there is. That is proved. So a caller has to stop at a refusal and find another budget. None is made for it.

**The price is the replay.** For a search at 56,811 and a page of 50,000 transitions, the first desk takes 496 ms and the second 908. One desk that never stops takes 931 for all of it.

## 2. How it works

`Moving` has three parts. The desk is CA31M's, unchanged.

- **The text.** `frame-of` takes the text of a search from the last frames.
- **The caller** (`going-on`) opens the text, asks for a replay of as many transitions as the desk names, and then for its pages. At any other word than the one it asked for it stops.
- **The desks** (`attempts`). There is a list of budgets, one for each desk, known from the start. If a desk sent no page, the next one has its turn. After a page the text is out of date, so no other desk opens it.

A budget has six numbers: credit for replays, new transitions, room, symbols to read, searches, and commands.

## 3. What is proved

This holds for every client of Saved, all stores, all ways to write replies, and every fuel. The fuel is a part of the text.

| Statement | Name in `CA32M.Right` |
| --- | --- |
| The last frames of a desk have the text of every open search that has its number | `frame-at-end` |
| So also if the last command was a page that was declined, whatever the room is | `after-decline` |
| With enough of all six numbers, the second desk says that the text is opened and that it is at T, and then just the pages of `suffix`. All charges are given: T replays, and as many new transitions as the pages need | `goes-on` |
| `suffix` is what the search that never stopped says after the pages before. Answers, order, numbers and status are the same | `never-stopped` |
| With less credit than T, the reply has T and the credit. Nothing is made, and only the reading of the text is charged | `one-short` |
| With T, but less than T left after the replay, a desk that declines pages declines the first one again | `declined-again` |
| However often a page is asked for at such a desk, none comes | `in-vain` |
| A text offered for another query gives no replay, no transition and no page, whatever the budget is | `other-query` |
| All desks together replay, make, read, send and say no more than all their budgets, however each attempt ends and whoever asks | `accounts` |

**The premises of `goes-on`** are in two records. `Arrives` is enough to come to T: two commands, one free place, a text within the limit, T credit, and room for two replies and a last frame. `Enough` adds one command for each page, new transitions for all of them, room, and the credit `reserve`. That is the largest number at which a page begins.

**Not proved:** that the premise on the room is the least one, time, and live data.

## 4. Small cases

The search has 18 transitions, with answers after 6, 8, 15 and 17. A first desk takes it from 8 to 15 and declines the next page, as only 8 are free. The text at 15 goes to a second desk. All replies and charges are written by hand, for all pairs of stores.

| Credit of the second desk | What is seen |
| ---: | --- |
| 14 (T − 1) | the text isn't opened (`below-T`) |
| 15 (T) | opened and replayed, and the page is declined with 0 free (`at-T`) |
| 15, at a desk that keeps the old search | all answers (`kept-with-T`) |
| 29 | declined with 14 free (`one-less`), and again each time (`in-vain`) |
| 30 | all answers (`enough`) |
| 31 and 32, with two pages | the second page begins at 17. With 31 it is declined, and with 32 it comes (`two-pages`) |
| 99, for another query | refused, and nothing is made (`changed-query`) |

`all-tries` has desks with 14, 15, 30 and 99, one after another. The first two fail and are paid for, the third goes to the end, and the fourth isn't opened. With only the first one, no other desk appears (`no-refill`).

**Checks that must fail:** `CreditT`, a page offered with a credit of T. `OneLess`, the text opened with T − 1. `OtherQuery`, a text that another query goes on from.

## 5. The compiled client

`run.py check` compares the client with a model of the desk (CA30M's) and with the transitions that give answers, on Saved's coin queries. No proof is compiled in.

- **One to four desks.** 15,904 runs print what is expected, for both ways to deal with a lack of credit. In 500 cases with just the credit of the theorem all pages come. With one less, one of them is declined in all 500. At a desk that keeps the old search, T is enough in all 500. The rooms and other limits are around what is needed. Texts of other queries, damaged ones, and numbers that a search doesn't have never give a page.
- **From desk to desk.** 36 searches went over 889 desks by their last frames until they were over, with 152 texts that weren't opened and 891 declined pages between. All answers came, each once, and each transition was new just once.

**Transitions, as GHC counts them,** for a search of 126, from 63 on. Both stores give the same.

| Credits of the desks | Replayed | New |
| --- | ---: | ---: |
| 62 | 0 | 0 |
| 63 | 63 | 0 |
| 146 | 63 | 21 |
| 147 | 63 | 63 |
| 62, 63 and 147, one after another | 126 | 63 |

**The count found a fault that no proof could.** At first the client made each replay twice. A reply that is used twice was named by `where`, and compiled Agda works that out at each use. The values are equal, so all theorems and all printed replies were right. Now the reply is passed on as an argument.

**Time and memory.** T is 56,811, and the page after it has 50,000 transitions. GHC with its usual optimisation, seven interleaved rounds after a warm-up, nothing else of ours running, one process for each run, whose start takes 5 ms (4 to 6). No run was stopped by a limit. All samples are in [`agda/ca32m/recorded/`](../../agda/ca32m/recorded).

| What is done | Lists: median ms (range) | Allocated MB | Most live MB | Compressed: median ms (range) |
| --- | ---: | ---: | ---: | ---: |
| one desk that never stops | 931 (836 to 1,204) | 989 | 0.5 | 540 (385 to 859) |
| the first desk: to T, a declined page, and the last frame | 496 (411 to 530) | 588 | 0.5 | 269 (225 to 336) |
| a second desk with T − 1 | 5 (5 to 6) | 0.2 | 0.05 | 6 (5 to 8) |
| a second desk with T | 472 (420 to 533) | 578 | 0.5 | 290 (238 to 344) |
| a second desk with 2 T | 908 (862 to 963) | 979 | 0.5 | 516 (410 to 967) |
| a second desk with T that keeps the old search | 1,293 (1,232 to 1,547) | 979 | 116 | 905 (781 to 1,020) |
| desks with T − 1, T and 2 T | 1,430 (1,233 to 1,613) | 1,557 | 0.5 | 850 (721 to 915) |

A second desk that keeps the old search needs half the credit, and 116 MB instead of 0.5. A desk with just T costs a whole replay and sends no page. The ranges for the compressed store are wide, so only large differences count there. "Most live" is from a separate run in which the collector works very often.

## 6. Limits

- The first desk has to have room for the last frame. A caller that says it is done gets none, so it should ask for the text before that.
- The credit has to be known before the second desk is opened. The reply of the first desk names T, and `reserve` needs the lengths of the pages, too.
- With pages of one transition the credit has to be T and nearly the length of the whole search. One large page needs only 2 T.
- One family of queries for the runs, and one compiler.

## 7. Recommendation

1. A client whose page was declined should open the text of the last frame at a new desk. It should ask for T plus the number where its last page begins, or use a desk that keeps the old search and ask for T.
2. It should never repeat the request at the same desk.
3. Nothing in Saved is changed, and no adoption is proposed.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca32m/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base be9e3a710e05983cd126d2d6187236abf04083e6`
- `nix-shell agda/toolchain.nix --run 'python3 agda/ca32m/run.py check'`, and `measure DIRECTORY`
- `CLEAP_AGDA_BASE=be9e3a710e05983cd126d2d6187236abf04083e6 agda/scripts/check.sh`

The last runs all parts of the check, and CI runs the same parts on every head of the pull request. It was not run here.
