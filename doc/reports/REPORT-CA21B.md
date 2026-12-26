# Report: step CA21B (a client that saves only its actual work)

26 December 2026 · Claude for Timothy Barbour · Brief: CA21B in `doc/TASK-AGDA-CA21.md` (PR 724) · Trace [`doc/trace/CA21B.md`](../trace/CA21B.md) · Base `c48309a1e6ad5744a1ea54d5d133a3edde6903cf` · Sources [`agda/clients/CA21B/`](../../agda/clients/CA21B), [`agda/test/refused/CA21B/`](../../agda/test/refused/CA21B), [`agda/ca21b/`](../../agda/ca21b)

## 1. Answer

**A client can put its search away between any two pages and save one number.** It adds up the transitions that its replies report. From that number it gets the very session back, and reads the same pages as a client that never stopped. This is proved for every tree, first limit and list of requests, and for every choice of when to save. The compiled client does it, also from one process to the next.

**It pays with time.** Going back makes all the saved transitions again. When the client did so after each of 41 pages, all of them took 47 ms and not 6. After every 8th page it took 12 ms.

**What is freed is the search, if the client doesn't hold the tree's root.** With 5.0 MB of search between two pages, 85 KB were left. With the root held it was 3.5 MB, because a tree remembers what was looked at.

## 2. What is proved

`rs` is any history from the beginning, and `spent rs` its number of transitions (CA19J). Names are in `CA21B.Exact`.

| Statement | Name |
| --- | --- |
| Whenever the client saves, its pages and numbers are those of a client that never does | `same-pages` |
| The number `spent rs` gives back the session that `rs` left | `back-again` |
| So every later request has the same reply and leaves the same session | `goes-on` |
| Going back makes `spent rs` transitions | `costs` |
| A number read from outside is taken if a history has it, and then gives that history's session | `real-taken` |
| A number larger than the whole search is refused | `beyond-refused` |

`same-pages` compares with `read`, which is written with CA11J's `more` and CA19J's `used-by`, and knows nothing of saving or of how the client counts.

The definitions composed are CA20I's `more-counted`, with `same-reply` and `same-count`, and CA20J's `restored`, `real` and `resume`. `CA21B.Paging` restates CA20J's two ways back without their answers, because CA20J has them in one module with its proofs. `back-again` and `is-resume` tie them to CA20J's.

## 3. Smallest separating example

The tree `deep` has the answers 2 and 1, after 3 and 8 of its 9 transitions. The client asks for 1 answer within 100, then for 1 within 3, then for 1 within 100, and puts its search away after each page.

| What is saved | First page | Second | Third |
| --- | --- | --- | --- |
| The transitions reported | 2, saves 3 | none, saves 6 | 1, saves 8 |
| The sum of the quotas | 2, saves 100 | none, saves 103 | none. The 1 is lost |

These are `every-page` and `answer-lost`. The refused file `SummedQuotas` claims that both read the 1.

## 4. Controls

In `CA21B.Controls`, with every page written by hand, and in [`agda/ca21b/run.py`](../../agda/ca21b/run.py).

| Case | Where | Result |
| --- | --- | --- |
| Equal answers | `equal-answers` | The second 7 comes once, although the first is found again on the way |
| A long gap | `run.py`, tree h | Pages without an answer are saved and gone on from |
| The last number of a search | `last-number`, `run.py` | Taken. Nothing follows |
| One past it | `one-past`, `run.py` | Refused. The file `OnePast`, which takes it, is refused by Agda |
| The sum of the quotas | `answer-lost`, `run.py` | Other answers in 62 of 195 histories. In the others, no answer lay between the two numbers |
| The number of another history | `another` | Taken, since it is a number of this search |

## 5. The compiled program

`run.py check` passed:

- **Pages:** 1,314 runs printed what a separate model in Python expects, for six ways of saving or not saving. On generated trees, 72 runs agreed with one another.
- **Processes:** 22 pages, each from a new process that was given nothing but the number printed by the one before.
- **No proof** is compiled into the client.

**What GHC counted**, without its optimiser. Openings of rounds aren't in these numbers. The last column has one for each answer that is put in order, and one for each page.

| Tree and pages | Client | Transitions | Of them made again | Answers put in order, and pages |
| --- | --- | --- | --- | --- |
| 256 equal answers, 13 pages of 20 | Never puts the search away | 511 | 0 | 269 |
| | After each page | 5,131 | 4,620 | 269 |
| | After every 8th page | 926 | 415 | 269 |
| | Asks for all answers again, and leaves out the old | 5,131 | 4,620 | 1,829 |
| A gap of 1,023 transitions, 11 pages within 100 | Never puts the search away | 1,023 | 0 | 12 |
| | After each page | 6,441 | 5,418 | 12 |
| | After every 8th page | 1,814 | 791 | 12 |

**No old answer is put in order again.** The way back finds the old answers, but drops them before anything reads them. The last client of the first tree shows what it costs otherwise.

**Cost.** Seven rounds after a warm-up, clients interleaved, a new process each time. The time is that of the whole process.

| Load | Client | Transitions, with those made again | Median ms (least to most) | Allocated MB | Most live MB | Most live between two pages, KB |
| --- | --- | --- | --- | --- | --- | --- |
| 4,096 equal answers, 100 on a page | Never puts it away | 8,203 | 6 (5 to 7) | 6 | 0.96 | 977 |
| | After each page | 254,483 | 47 (47 to 47) | 120 | 1.01 | 104 |
| | After every 8th page | 40,738 | 12 (11 to 12) | 21 | 0.98 | 977 |
| | After each page, root held | 254,483 | 42 (41 to 44) | 93 | 1.14 | 520 |
| | Asks for all again | 254,483 | 49 (47 to 52) | 129 | 0.99 | 106 |
| A gap of 2^15 transitions, 1,000 on a page | Never puts it away | 32,781 | 18 (18 to 19) | 16 | 5.02 | 5,041 |
| | After each page | 560,781 | 203 (202 to 205) | 292 | 4.96 | 85 |
| | After every 8th page | 112,781 | 46 (43 to 47) | 57 | 4.97 | 5,041 |
| | After each page, root held | 560,781 | 183 (181 to 185) | 212 | 6.06 | 3,468 |
| | Asks for all again | 560,781 | 200 (198 to 203) | 296 | 5.01 | 85 |

- **Only the memory between pages gets smaller.** The most live data at any time stays, since the search is rebuilt for the next page.
- **What is left, some 60 to 100 KB,** is the program itself and the list of requests that are still to come.
- **Holding the root** saves some time, because the tree isn't built again. It keeps the part of the tree that was explored.
- Saving after every 8th page holds the search in between, so its most live data between pages are those of the client that never saves.

[`recorded/`](../../agda/ca21b/recorded) has the raw times. The last column comes from a driver of its own, `Marked`, which makes a major collection after each page. The most live data come from runs with frequent collections, `-G1 -A256k -F0.1`. Neither is timed. Built by the pinned Agda with GHC's flags `-rtsopts`, and for the counts also `-O0 -prof -fprof-auto-top`. The helper stops a run at its limits of time and memory, and none that is reported was stopped.

## 6. Limits

- The list store, finite trees and steps of one. For the compressed store, CA20K and CA21A have the parts, but they aren't composed here.
- The number needs its tree, first limit and version of the search. Nothing in it says which (CA20J).
- `read-back` checks a number by making its transitions, so a large wrong number costs the whole search. Bounding that is CA21D's task.
- The memory results are measured, and depend on how the client is written. The theorems say nothing about them.
- The total work of saving after each page grows with the square of the number of pages.

## 7. Recommendation

1. **Save the reported transitions, never the quotas.**
2. **Keep the search while its memory can be afforded, and save the number beside it.** Put the search away for long waits, or for a restart.
3. **Give the client a way to build its tree, not the tree.** Otherwise it frees much less than it seems to.
4. Take these measurements into the decision whether the shared session should report its transitions.

## 8. Reproducing this

- `cd agda/clients && agda CA21B/Exact.agda && agda CA21B/Controls.agda`
- `agda/caf2/run.sh roots $(cat agda/ca21b/roots.txt)`
- `python3 agda/ca21b/run.py check`, and `python3 agda/ca21b/run.py measure DIRECTORY`
- `python3 agda/caf3/gate.py inventory --base c48309a1e6ad5744a1ea54d5d133a3edde6903cf`
- `CLEAP_AGDA_BASE=c48309a1e6ad5744a1ea54d5d133a3edde6903cf agda/scripts/check.sh`

All run in the shell of `agda/toolchain.nix`. The third is run by hand. CI runs the last one's eight parts.
