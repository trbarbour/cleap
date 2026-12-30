# Report: step CA31I (an indexed reader made again from a saved place)

28 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA31.md` (PR 1259), CA31I · Trace [`doc/trace/CA31I.md`](../trace/CA31I.md) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` · Sources [`agda/clients/CA31I/`](../../agda/clients/CA31I), [`agda/test/refused/CA31I/`](../../agda/test/refused/CA31I), [`agda/ca31i/`](../../agda/ca31i)

## 1. Answer

**The whole state of CA30I's reader can be made again from a small place.** A place has the choices at the splits that lead to the block, and the bits of the next row. With the plan, the fuel and the first decisions it gives back the very same state: block, index, solved conditions, row, and the blocks behind it. So all later replies and the status of what is left are the same, on both sides of every split. This is proved for all plans.

**Nothing wrong comes back.** Whatever place is accepted, the reader does come to that state after some number of answers. A row of the other side is refused where it doesn't fit there. The index can't be mixed up, since it is always made from the choices that the place names.

**The first decisions have to be saved too.** With one decision changed, the same place can be accepted and give other answers (157 of 2,400 compiled requests). So a slip, the place as data, carries the fuel and the first decisions, and is refused if either differs. In one process the types do this.

**Keep the state if you can.** Making it again costs an index and a start of the solver at every return. For a page of one answer that is 34 ms against 7, and 84 against 9 with 32 long decisions. With 16 answers a page it is 9 against 8, and 14 against 9.

**A surprise: places take more memory than kept states,** about twice as much for a thousand readers of one request. The kept ones share their index, solved conditions and later blocks. A place is for a reader whose process has to let go of them, and not for saving memory in one process.

**Recommendation:** keep the typed state in the process. Use a place where that isn't possible, with pages of 16 answers or more. No file format changes here.

## 2. How it works

| Module | Content |
| --- | --- |
| `Place` | Places, slips, and the way back. No proof |
| `Exact` | The theorems, and `Held`, a kept state with its choices in the type |
| `Cost` | The steps along names for one return |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison prints. Not in the verified core |

**The reader needs no new record of its way.** A block of CA30I knows its decisions and how many of them were drawn on the way. The choices are those newest ones (`way`). A split that was already decided isn't a choice, and isn't saved.

**The way back** (`back`) starts CA30I's index with the first decisions, walks down once along the choices, and extends the index at each. It then looks at the price again, starts the solver for that one block, and tests whether the row is one of its rows. The blocks behind are made on demand, as in the reader.

**Three ways to be refused:** the choices don't lead to a block, the block isn't paid or has no rows, or the row isn't one of them.

## 3. What is proved

For all plans, fuel, first decisions and numbers of answers.

| Statement | Name |
| --- | --- |
| **The state that was saved comes back, whole** | `comes-back` |
| **The replies from there are those of the search from there on,** for any number of them | `on-from-place` |
| The status of the blocks still to come is the same | `same-still` |
| **What is accepted is a state that the reader comes by,** and its block has the choices of the place | `only-its-own` |
| A kept state gives the index of its own choices | `index-of`, `hold` |
| A slip is admitted for its own request, and for no other fuel or decisions | `own-slip`, `no-other` |
| **A return writes each first decision and each choice once,** as much as an index of all of them | `return-writes`, `counts-down` |
| That is at most two steps for each bit of the names | `making-≤` |

A state that is kept writes nothing on a return. The counts are for the definitions with every write made.

## 4. Controls

| Case | What happens | Name |
| --- | --- | --- |
| A split with one free side and one with a condition, saved after 0, 1, 2 and 3 replies | The slips and all later replies, by hand, on both sides | `slips`, `both-sides` |
| **The opposite choice,** with the row of the first side | Refused, both ways | `crossed` |
| No choice, a choice about another name, a row that is too short or too long | Refused | `misfits` |
| **A decision is added** | Without the comparison: 2 more answers instead of 3. With it: refused | `unseen-change` |
| A decision about the split's own name | Refused, since the choice isn't free any more | `decided-split` |
| An older decision hidden by a newer one is left out | Refused, although the replies would be equal | `hidden-decision` |
| A block that was cut lies before the place | What is left says "exhausted", the whole request "cut" | `after-the-cut` |

A row of one side that is also a row of the other side can be read there. It is then a right place of that other side, and its replies are that side's.

**The status of the whole request isn't in a place.** `ends` gives it from the request alone.

| Wrong account | Refused file |
| --- | --- |
| The index kept on one side, on the other side | `KeptIndex`; accepted for its own side |
| The place of the search without decisions, for one with a decision | `OtherDecisions` |
| The same as data | `ChangedSlip` |
| The status of what is left, as that of the whole request | `WholeStatus` |

I also planted ten faults in copies of `Place`, and the proofs in `Exact` refuse all of them: the choices in the wrong order, the sides exchanged, the name of a choice not compared, the later side left out or with the parent's index, the row not tested, the guards left out, and a slip whose fuel, decisions or decided values aren't compared.

**Writes of one return,** in steps along names with 20 equal bits in front:

| Case | Each return | Name |
| --- | ---: | --- |
| One block, no decision | 0 | `one-block` |
| One block, 8 decisions | 180, so 540 for three | `one-block`, `three-returns` |
| Behind five splits | 109 | `behind-five` |
| One return to each of the six blocks | 411 together, against 218 for one index handed down | `six-returns` |

## 5. Compiled

[`agda/ca31i/run.py`](../../agda/ca31i/run.py) reads the answers page by page, with five readers, and compares them with an account in Python that tries every row. **2,400 requests agree,** 510 of them with a return, 1,112 returns in all: 284 with first decisions, 70 with a name decided twice, 102 with returns to different blocks. The status of what is left, the writes of each return and the slips agree as well. So do the answers when all readers are collected first and asked afterwards, the last one first.

**Work in the running program,** by GHC's own counting, with names behind 64 equal bits:

| Plan, answers in a page | Returns | Kept: label steps, solver starts | Made again: label steps, solver starts |
| --- | ---: | ---: | ---: |
| One block of 2 names, 1 | 3 | 65, 1 | 260, 4 |
| One block of 8 names, 1 | 255 | 859, 1 | 219,904, 256 |
| One block of 8 names, 16 | 15 | 859, 1 | 13,744, 16 |
| 32 decisions, one block of 8 names, 1 | 255 | 3,115, 1 | 797,440, 256 |
| 33 blocks of 2 names in a chain, 1 | 131 | 12,935, 33 | 323,343, 164 |
| 33 blocks of 2 names in a chain, 16 | 8 | 12,935, 33 | 33,826, 41 |

**Times** in milliseconds for 10 equal requests in one new process: median (least to most) of seven rounds after a warm-up, the order mixed. A process without a request takes 3.16 (2.94 to 3.27).

| Plan, answers in a page | Kept | From a place | From a slip | Landed list, kept | From the first state |
| --- | ---: | ---: | ---: | ---: | ---: |
| One block of 2 names, 1 | 3.46 (3.36 to 3.62) | 3.37 (3.12 to 3.70) | 3.95 (3.81 to 4.33) | 3.42 (3.07 to 3.64) | 3.46 (3.13 to 3.74) |
| One block of 8 names, 1 | **7.24 (6.85 to 8.32)** | 33.73 (32.89 to 34.05) | 54.54 (53.61 to 54.87) | 7.62 (7.07 to 9.31) | 19.71 (19.37 to 20.05) |
| One block of 8 names, 16 | 7.94 (6.85 to 8.20) | 8.83 (8.36 to 9.61) | 10.52 (9.69 to 12.22) | 7.88 (7.20 to 8.21) | 8.48 (7.73 to 9.57) |
| 32 decisions, one block of 2 names, 1 | 6.22 (5.32 to 6.32) | 6.68 (6.21 to 7.41) | 7.37 (7.25 to 8.21) | 6.55 (6.50 to 6.76) | 6.44 (5.58 to 6.76) |
| 32 decisions, one block of 8 names, 1 | **9.32 (8.55 to 9.98)** | 83.59 (82.21 to 86.96) | 137.03 (136.49 to 137.92) | 12.62 (12.04 to 13.14) | 22.84 (22.09 to 23.20) |
| 32 decisions, one block of 8 names, 16 | 9.12 (8.51 to 10.53) | 13.70 (13.33 to 14.48) | 18.85 (18.08 to 20.35) | 13.16 (12.13 to 13.89) | 10.72 (9.81 to 11.24) |
| 33 blocks of 2 names in a chain, 1 | **11.57 (10.66 to 12.07)** | 72.51 (71.81 to 79.65) | 80.68 (79.86 to 83.45) | 64.35 (62.69 to 64.96) | 58.69 (57.16 to 59.97) |
| 33 blocks of 2 names in a chain, 16 | **10.99 (10.31 to 11.90)** | 15.56 (15.18 to 16.74) | 17.30 (16.33 to 24.35) | 63.43 (62.75 to 65.44) | 15.78 (14.62 to 17.71) |
| 32 decisions, 8 blocks of 4 names, 16 | **9.24 (8.88 to 9.76)** | 12.12 (11.41 to 12.86) | 14.69 (13.86 to 15.31) | 33.04 (32.13 to 34.11) | 10.74 (10.52 to 11.35) |
| 8 blocks of 32 names in a chain, 1 | **31.41 (30.37 to 33.65)** | 43.48 (42.93 to 44.21) | 44.64 (43.90 to 45.50) | 98.11 (97.51 to 99.09) | 66.29 (63.97 to 67.39) |

**What this says:**

- **One short block is where a place loses most.** There the landed list, kept, is as good as the index, and every return pays for a new index and the solver.
- **With many blocks a place still beats the landed list,** if the pages have 16 answers.
- **Comparing a slip adds up to two thirds** to the return for one-answer pages, most of it for the 32 long decisions. For the block of 8 names without decisions the cost is the comparison of the fuel, 1,000, in unary. A program with large fuel should compare it as a machine number. (Since step [CA34N](REPORT-CA34N.md) it does.)
- **"From the first state"** keeps the first state of the request and passes over the answers seen. It is cheap for few answers and grows with their square. It is no way back for a process that kept nothing.

**Live data,** all readers of one request collected at the same time, by GHC's `-t` with a copying collector that sees everything at each of its 134 to 274 collections:

| Request | Kept with its index | As places | Kept with the landed list |
| --- | ---: | ---: | ---: |
| 1,023 readers of one block of 10 names | 203 kB | 380 kB | 203 kB |
| The same with 32 decisions | 264 kB | 444 kB | 255 kB |
| 1,039 readers in 65 blocks of 4 names | 793 kB | 1,576 kB | 862 kB |

The 32 long decisions and their index add about 61 kB once, and not for each reader. The readers of different requests share nothing, and I didn't measure that case.

Four processors, a load of 0.83 before the start. While the timing ran I only edited files on that machine. All cases are in `times.txt`, all rounds in `raw.csv`.

## 6. Limits

- The plan isn't compared. It has functions in it. In one process the type ties a place to its plan. For data the caller has to know that it is the same one, as with CA30J's codes.
- A slip isn't a file format. It is a value in one process.
- The proved counts leave laziness out, and leave out the solver, which costs more than the index for wide blocks.
- The plans have at most 65 blocks, and 32 names in a block. Names have up to 74 bits.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=c0e7d49f9158c8249a417565d5e62a1fa2ca18a7 agda/scripts/check.sh` | Passed, all 12 parts, on 28 December, in one tree with the other two steps of this thread, which share no file with this one |
| `agda/caf2/run.sh roots $(cat agda/ca31i/roots.txt)` | Passed. The four modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca31i/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the steps. **Measured:** times and live data. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.
