# Report: step CA29C (two ways to tell the keys, on whole plans)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA29.md` (PR 1148), CA29C · Trace [`doc/trace/CA29C.md`](../trace/CA29C.md) · Base `b19ded70933e805712f383c5b68402905aaaf960` · Sources [`agda/clients/CA29C/`](../../agda/clients/CA29C), [`agda/test/refused/CA29C/`](../../agda/test/refused/CA29C), [`agda/ca29c/`](../../agda/ca29c)

## 1. Answer

**A client that reads a plan can't tell CA19B's list from CA27D's index.** Both give the answers of the search, in its order, for any number of answers and for a request that ends inside the first block. This is proved for all plans, fuel and earlier decisions.

**In bits of names, the list is ahead up to four different names, and the index from five on,** for the names 1, 2, 3 and so on behind 8 or more shared bits. Without shared bits the change comes after six. For one name the two look at the same number of bits.

**Decisions favour the list when the block is small.** The index first writes every decision, in each block again. The list finds the newest decision at once.

**On whole plans the gain is smaller than for the conditions alone: at most two fifths of the time in the cases timed, and little or none for few names.** For the conditions of 64 long names it is two thirds. The reader also computes the price of each block, and the price compares the names with each other as the list does. The index can't save that part, which is a third to a half of the work on names here.

**No threshold can be read off the source.** A bound in bits is provable, and section 6 has one. It says nothing about the time, where up to 8 names can't be told apart.

**Recommendation: leave CA19B as it is.** If blocks with many long names become usual, the price should come from the index too. Without that, a third to a half of the comparisons stay.

## 2. How the comparison is made

`Reader` is CA23G's reader with one parameter, the function that makes a block's conditions. States, cursor, prices and order are CA23G's own definitions. So both ways run in the same reader, and CA23G's landed reader runs beside them.

| Module | Content |
| --- | --- |
| `Reader` | The part that runs. No proof |
| `Exact` | The answers, for any conditions with the right meaning; an early cut |
| `Told` | CA19B's conditions once more with a list of what was seen, proved to be `told`'s |
| `Cost` | Steps along names for one block, with bounds from above and below |
| `Whole` | The steps of a plan up to the last answer |
| `Controls` | Closed cases, and what goes wrong |
| `Program` | What the compiled comparison prints. Not in the verified core |

**One step** compares one bit of two words or finds that one of them ends, as in CA27D. CA27D's counts left out the writes for the decisions. They are included here (`opening`), with the steps that copy shared bits.

## 3. What is proved

For all plans, blocks, decisions and fuel. A block has n positions, e different open names and p decisions. No name has more than L bits, and all of them begin with the same w bits.

| Statement | Name |
| --- | --- |
| **Any conditions that hold of exactly the consistent rows give CA23G's answers,** for every number q | `reads`, `same-as-landed` |
| So do the list and the index. The first q answers are the search's | `by-list`, `by-index`, `by-search` |
| A later request goes on where the last one ended | `reads-on` |
| **If the first blocks have q answers, the blocks behind them make no difference** | `early` |
| CA19B's conditions are the ones made with the list | `told-listed` |
| **Without decisions the two give the very same conditions** | `same-conditions` |
| The index takes at most (2p + n + 2e)(L + 1) steps, the writes for decisions and all copying included | `indexing-≤`, `indexing-within` |
| The list takes at most n(n + p)(L + 1) | `listing-≤` |
| **For n different open names the list takes at least (w + 1) for each pair** of them, and of one of them and a decision | `listing-≥` |
| n + 1 different names, no decisions: the index is no worse if 6(L + 1) ≤ n(w + 1) | `enough-names` |
| The same with decisions, with its own condition | `index-wins` |
| For any two positions the list is no worse | `two-positions` |
| For one name, however often, the two take equally many | `one-key` |
| A reader's steps up to its last answer are at most those of all blocks that are entered and paid | `bill-≤`, `index-plan` |

The status needs the prices only. It is CA23G's `ends` for both ways, without a change.

These are counts of the definitions, with every write made. A lazy program may leave some out (section 5).

## 4. Controls

| Case, 20 shared bits unless said | List | Index | Name |
| --- | ---: | ---: | --- |
| 4 different names | **128** | 152 | `four-names` |
| 5 different names | 214 | **196** | `five-names` |
| 8 different names | 603 | **335** | `eight-names` |
| 5 names that share nothing | **14** | 16 | `five-short` |
| 8 names that share nothing | 43 | **35** | `eight-short` |
| One name 8 times | 154 | 154 | `one-name` |
| 8 decisions, one position with the newest of them | **22** | 202 | `newest-decided` |
| 8 decisions, 4 other names | 824 | **367** | `after-eight` |

**A plan of three blocks,** read by hand: 4 answers in all. For 1, 2, 3 and 4 answers the list takes 4, 4, 233 and 240 steps, and the index 6, 6, 207 and 214 (`for-each-answer`). With one unit of fuel less the middle block isn't paid, gives no answer and costs no steps for its conditions (`middle-unpaid`).

| Wrong account | Refused file |
| --- | --- |
| Four names are enough for the index | `FourNamesEnough`; accepted for five |
| The decisions are written for nothing | `OpeningForgotten`: 202, not 22 |
| A request with one answer too many doesn't see the next block | `OneAnswerTooMany` |
| Both ways name the same places after a decision | `SamePlaces`: 8, not 6 |
| Conditions that leave the decisions out | `DecisionLost`: 3 answers, not 2 |

I also put nine faults into copies of the modules. Examples: an unpaid block is solved, a block without a solution ends the reader, a block is billed twice, the decisions of the start are used in every block, and the writes for the decisions are left out. Agda refuses the proofs for each.

## 5. Compiled

[`agda/ca29c/run.py`](../../agda/ca29c/run.py) compares the program with an account in Python that tries every row and describes the index by the set of its names. **2,400 plans agree** in the answers by all three readers, the status, the steps of each block and up to the last answer, the conditions and the places in them. In 1,300 the reader stops before the last block that costs something. The list takes fewer steps in 2,040 blocks, the index in 1,727, and in 579 they are equal. A reader that forgets the decisions gives other answers in 586, so the comparison would notice it.

**Steps in the running program,** by GHC's own counting, for one block of different names behind 64 shared bits:

| Names | List | Index | The index by the definitions |
| ---: | ---: | ---: | ---: |
| 2 | 65 | 65 | 195 |
| 4 | 392 | 392 | 460 |
| 6 | 982 | 658 | 726 |
| 8 | 1,835 | 924 | 995 |
| 64 | 132,792 | 8,622 | 8,735 |

The list's count is exactly the proved one. The index does less than its definition: the program never makes a write that no later question needs. So the tie moves to four names here.

**Whole plans.** Eight blocks of 32 positions, one behind the other, all answers read, 64 shared bits:

| Names in a block | Steps that compare names with each other, CA19B | With the index | In the index |
| --- | ---: | ---: | ---: |
| 32 | 674,817 | **339,931** | 36,557 |
| 4 in turns | 103,635 | 54,340 | 21,600 |
| 1 | 42,361 | 23,703 | 19,710 |

The steps that stay are those of the price (CA18D's `need`) and of the route. For the first block the price takes exactly as many as the list: 34,743 each.

**Times** in milliseconds for 20 equal requests in one new process: median (least to most) of seven rounds after a warm-up, the order mixed. A process without a request takes 3.87 (3.64 to 4.68).

| Conditions of one block, 64 shared bits | Reading the names alone | List | Index |
| --- | ---: | ---: | ---: |
| 2 names | 4.37 (4.05 to 4.87) | 4.49 (4.20 to 5.66) | 4.62 (4.13 to 4.94) |
| 4 names | 4.72 (4.51 to 5.30) | 5.01 (4.67 to 5.77) | 4.95 (4.76 to 5.40) |
| 6 names | 5.26 (4.97 to 5.43) | 5.54 (5.36 to 5.96) | 5.23 (5.11 to 6.25) |
| 8 names | 5.68 (5.45 to 5.96) | 6.11 (5.95 to 7.54) | 5.96 (5.74 to 6.72) |
| 16 names | 6.83 (6.50 to 7.27) | 8.69 (8.50 to 9.18) | 7.49 (7.18 to 9.05) |
| 64 names | 11.08 (10.65 to 12.08) | 41.53 (40.67 to 42.52) | 13.63 (12.94 to 14.21) |

With 0 shared bits only 64 names differ: 6.56 (6.26 to 7.20) with the list and 5.76 (5.36 to 6.15) with the index.

| Whole plan | CA23G's reader | With the list | With the index |
| --- | ---: | ---: | ---: |
| 8 blocks: 32 names, 0 bits shared, answers wanted: 1 | 13.46 (13.05 to 14.35) | 13.64 (13.10 to 14.26) | 13.77 (12.78 to 14.60) |
| 8 blocks: 32 names, 0 bits shared, answers wanted: 8 | 32.71 (32.06 to 35.23) | 33.10 (32.46 to 34.03) | 31.69 (29.31 to 33.16) |
| 8 blocks: 4 names in turns, 0 bits shared, answers wanted: 1 | 15.07 (14.57 to 17.32) | 15.15 (14.59 to 16.21) | 15.39 (14.44 to 16.85) |
| 8 blocks: 4 names in turns, 0 bits shared, answers wanted: 8 | 44.69 (44.19 to 48.72) | 45.17 (44.29 to 46.56) | 45.03 (44.14 to 50.33) |
| 8 blocks: one name, 0 bits shared, answers wanted: 1 | 15.06 (14.03 to 16.39) | 15.02 (14.45 to 15.95) | 15.00 (14.48 to 16.78) |
| 8 blocks: one name, 0 bits shared, answers wanted: 8 | 43.55 (42.29 to 45.27) | 43.35 (42.02 to 46.76) | 43.88 (42.75 to 45.71) |
| 32 decisions and one block: 32 other names, 0 bits shared | 8.16 (7.94 to 8.56) | 8.23 (7.93 to 8.75) | 7.45 (7.18 to 8.09) |
| 32 decisions and one block: the newest decided name, 0 bits shared | 4.49 (4.11 to 5.07) | 4.34 (4.22 to 5.00) | 4.68 (4.45 to 5.73) |
| 32 decisions and one block: all decided names, 0 bits shared | 8.82 (8.55 to 9.99) | 8.86 (8.41 to 9.38) | 8.52 (8.10 to 8.78) |
| 8 blocks: 32 names, 64 bits shared, answers wanted: 1 | 37.34 (36.55 to 41.32) | 37.64 (36.68 to 39.48) | 30.77 (29.40 to 32.01) |
| 8 blocks: 32 names, 64 bits shared, answers wanted: 8 | 211.85 (207.66 to 218.60) | 211.71 (206.69 to 217.91) | 146.21 (145.08 to 152.52) |
| 8 blocks: 4 names in turns, 64 bits shared, answers wanted: 1 | 25.80 (24.78 to 28.33) | 26.42 (24.67 to 27.67) | 24.63 (23.71 to 26.06) |
| 8 blocks: 4 names in turns, 64 bits shared, answers wanted: 8 | 102.22 (99.00 to 105.04) | 102.63 (97.74 to 108.54) | 94.20 (91.86 to 98.53) |
| 8 blocks: one name, 64 bits shared, answers wanted: 1 | 22.85 (22.15 to 25.28) | 23.69 (22.68 to 24.91) | 23.46 (22.82 to 25.40) |
| 8 blocks: one name, 64 bits shared, answers wanted: 8 | 83.54 (81.70 to 90.30) | 84.48 (82.15 to 89.00) | 86.93 (82.28 to 93.20) |
| 32 decisions and one block: 32 other names, 64 bits shared | 56.04 (55.35 to 59.11) | 56.12 (55.18 to 57.94) | 36.15 (35.36 to 38.53) |
| 32 decisions and one block: the newest decided name, 64 bits shared | 6.07 (5.72 to 6.60) | 5.97 (5.91 to 7.14) | 9.42 (8.73 to 9.55) |
| 32 decisions and one block: all decided names, 64 bits shared | 36.24 (35.35 to 37.05) | 36.51 (35.60 to 37.09) | 22.31 (21.75 to 24.36) |

CA23G's reader and the same one with a parameter can't be told apart, so the parameter costs nothing that shows. The one case where every run with the index is slower than every run with the list is the block with one decided name of 65 bits behind 32 decisions.

**Memory.** The index allocates more in every case: 1.8% more for eight blocks of 32 long names, and three times as much for one decided name behind 32 long decisions (12.5 MB against 3.9 MB). The live data that a collection saw stays below 0.6 MB for all. This is what GHC's `-t` reports, and it depends on when a collection runs. All rows are in `times.txt`, all rounds in `raw.csv`. Four processors, no other work of mine, a load of 0.61 before the start.

## 6. Positions, and the threshold

**A position is a unary number, whatever its name is.** To write out the variable of place x takes x steps. Engines `p`, `v` and `w` add the places of the conditions:

| 64 positions | Names alone: list, index | Names and places: list, index | Places alone, no name looked at |
| --- | --- | --- | ---: |
| The empty name each time | 4.59 (4.38 to 5.16), 4.69 (4.43 to 5.92) | 5.75 (5.26 to 5.84), 5.62 (5.37 to 5.92) | 5.39 (5.30 to 6.01) |
| One name of 65 bits | 11.51 (11.04 to 12.33), 11.69 (11.17 to 12.54) | 12.53 (11.59 to 13.01), 12.01 (11.71 to 13.75) | 6.83 (6.63 to 7.29) |
| 64 names behind 64 shared bits | 41.73 (40.52 to 43.35), 13.61 (12.96 to 14.08) | 41.48 (40.66 to 42.07), 13.36 (12.91 to 15.01) | 6.89 (6.73 to 7.46) |

One empty name leaves only the places, and 64 different names leave only the names, since they bring no condition. Without decisions both ways have the same conditions, so the places can't decide between them. After a decision the list binds a later position to the first one and the index binds it to the bit, so the sum of places differs (8 against 6 in `with-a-decision`).

**A threshold from the source alone** is defensible for steps along names only, and only with the names' shared bits as a premise: `enough-names`. For names that share nearly all their bits it asks for eight, and the counts change at five. For times it isn't defensible, for three reasons that this step observed:

- The program is lazy, so it does less than the definitions say, by an amount that depends on the later questions.
- Reading the names takes most of the time for up to 16 names.
- The price does the list's comparisons once more, whichever way the conditions are made.

## 7. Limits

- `bill` counts the steps of the conditions. The steps of the prices and the route are counted in the running program only.
- The index is made anew for each block. Blocks behind each other share their decisions, and an index handed down the route would write each once. I didn't build that.
- By CA27D's `writes-exact` the number of writes is the block's price. A reader that takes the price from the index would save the comparisons that stay. That changes CA23G's reader and is left as a proposal.
- The plans have at most eight blocks and 64 positions in a block. Names have up to 71 bits.

## 8. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=b19ded70933e805712f383c5b68402905aaaf960 agda/scripts/check.sh` | Passed, all eleven parts: six on this branch alone, five in one tree with the files of CA29F and CA29J, which share nothing with these. The parts were run separately on one machine, side by side with other checks |
| `agda/caf2/run.sh roots $(cat agda/ca29c/roots.txt)` | Passed. The six modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca29c/run.py check'`, and `time` | As in sections 5 and 6. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the entries. **Measured:** the times. **Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account.
