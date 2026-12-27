# Report: step CA30I (one index of names for prices, conditions and splits)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA30.md` (PR 1202), CA30I · Trace [`doc/trace/CA30I.md`](../trace/CA30I.md) · Base `087b1f369ed54d39dcb70968ec6951830119a4de` · Sources [`agda/clients/CA30I/`](../../agda/clients/CA30I), [`agda/test/refused/CA30I/`](../../agda/test/refused/CA30I), [`agda/ca30i/`](../../agda/ca30i)

## 1. Answer

**The price of a block can come from the name index, and nothing that a client sees changes.** One pass over a block's names gives its conditions and its price. The price is CA18D's `need`, by CA27D's `writes-exact`. Replies and status are those of CA23G's landed reader, for all plans, fuel and earlier decisions, with names repeated in a block or decided twice.

**The index can also be handed down the splits,** so that a decision is written once and not again in each block behind it. It never costs more steps along names than writing the decisions anew for each block, by proof.

**With both, long plans over long names read up to six times as fast.** Eight blocks of 32 names behind 64 shared bits take 68 ms for 20 requests against 206 with the landed reader. 33 blocks of 2 names, one behind the other, take 21 against 132. CA29C's index alone reached 143 and 123.

**The list still wins for one block that asks for the newest of many long decisions:** 5.8 ms against 9.0. For one block of two names the two can't be told apart.

**A stale index can't be used by mistake.** Its type names the decisions that it is about. Agda refuses the index of one side of a split on the other side.

**Recommendation:** leave the landed reader as it is until plans with several blocks of long names are usual. Then this reader can replace it, since the replies are proved equal. That would be Tim's decision.

## 2. How it works

| Module | Content |
| --- | --- |
| `Known` | The index of a history with the evidence that it is up to date (`Kept`), and the pass that gives conditions and price |
| `Reader` | The reader. No proof except those inside `Kept` |
| `Exact` | Conditions, prices, replies and status |
| `Cost` | The steps that the history costs, both ways |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison prints. Not in the verified core |

The history's index has Booleans as values. A block needs CA27D's kind of values, which depend on the width of the block. `retyped` changes them, and since the program is lazy it makes only the nodes that a question passes. A block's own names are written into its own copy and are forgotten after it.

An index for (i, b) ∷ δ comes from one for δ by one write (`extend`). Both sides of a split start from the same parent, which persists. A split on a name that is decided takes the decided side and writes nothing.

## 3. What is proved

For all plans, blocks, fuel and decisions.

| Statement | Name |
| --- | --- |
| The index says of each name what the newest decision says | `known-right`, `asked-right` |
| With a block's kind of values it is CA27D's `decisions` | `same-index`, `in-block-right` |
| The conditions are CA27D's `indexed` | `told-right` |
| **The price is CA18D's `need`** | `price-right` |
| **The first q replies are CA23G's `read`,** and the search's | `same-replies`, `by-search` |
| **The status is CA23G's `ends`** | `same-status` |
| A later request goes on where the last one ended | `reads-on` |
| **The writes for the decisions, handed down, are at most those of an index made anew for each block** | `handed-down-≤` |
| Handed down, a plan's splits cost at most two writes each | `extending-≤` |

The counts are for the definitions with every write made. Questions and writes inside a block are the same both ways (`inner`).

## 4. Controls

| Case | Anew for each block | Handed down | Name |
| --- | ---: | ---: | --- |
| 8 decisions, one block, no split | 180 | 180 | `no-split` |
| No decisions, one split | 0 | 0 | `one-split` |
| Five splits, one behind the other | 411 | **218** | `five-splits` |
| 8 decisions, one split | 408 | **228** | `after-eight` |

- **Repeated names:** a block asks for the same name twice, and a split repeats the name of the split before it. The replies are written by hand and equal the landed reader's (`repeated-names`).
- **A name decided twice:** `false` is newer than `true`, and `false` counts (`newest-counts`).
- **Prices** of the names one, two, one: 2 with no decision, 1 with one decided, 0 with both (`prices`).
- **A stale index:** on the side where a name is true, the index of the other side has the right price and the wrong row. The parent's index has a wrong price and a row too many (`stale`). So an equal price is no evidence that an index is up to date.

| Wrong account | Refused file |
| --- | --- |
| The index of the false side on the true side | `StaleIndex`; accepted for its own side in `true-side` |
| The same with the types taken away | `StaleRows` |
| The oldest decision counts | `OldestCounts` |
| Each position costs a draw | `RepeatsPaid`: 2, not 3 |

I also put nine faults into copies of the modules. Agda refuses each: a new decision isn't written, repeats are paid, new names are free, the sides of a split are exchanged, a split isn't paid, the second side gets the parent's index, an unpaid block is solved, a block's own guards are left out, and a split counts one write.

## 5. Compiled

[`agda/ca30i/run.py`](../../agda/ca30i/run.py) compares four readers with an account in Python that tries every row: the landed one (list), CA29C's (index for the conditions, list for the price), this one with an index made anew in each block, and this one handed down. **2,400 requests agree** in replies, status, prices and steps. In 1,461 there are earlier decisions, in 300 a name is decided twice, in 1,496 a name comes twice in a block, in 400 a split repeats a name, and 815 are cut. The history takes fewer steps handed down in 575 and as many in 1,825. A reader with a stale index, wrong on purpose, gives other answers at 212 requests, so the comparison would notice it.

**Work in the running program,** by GHC's own counting, for all replies and names behind 64 shared bits. The first number is the steps that compare two names with each other, the second the steps along labels of the index:

| Plan | Landed list | CA29C's index | Anew in each block | Handed down |
| --- | ---: | ---: | ---: | ---: |
| One block of 2 names | 130 | 65 + 65 | 0 + 65 | 0 + 65 |
| One block of 32 names | 65,312 | 32,656 + 4,131 | 0 + 4,131 | 0 + 4,131 |
| 8 blocks of 32 names in a chain | 675,451 | 340,248 + 36,304 | 5,045 + 36,304 | **0 + 35,714** |
| 33 blocks of 2 names in a chain | 543,604 | 467,642 + 41,707 | 391,680 + 41,707 | **0 + 12,935** |
| 32 blocks of 2 names in a full tree | 67,168 | 44,064 + 14,784 | 20,960 + 14,784 | **0 + 12,318** |
| 32 decisions, 8 blocks of 2 names in a chain | 156,595 | 117,731 + 20,469 | 78,867 + 20,469 | **0 + 5,141** |
| 32 decisions, one block of the newest name | **142** | 71 + 2,112 | 0 + 2,112 | 0 + 2,112 |

The comparisons that stay when the index is made anew are those of the splits, which then ask the list of decisions.

**Times** in milliseconds for 20 equal requests in one new process: median (least to most) of seven rounds after a warm-up, the order mixed. A process without a request takes 3.59 (3.55 to 3.80). Names behind 64 shared bits:

| Plan | Landed list | CA29C's index | Anew in each block | Handed down |
| --- | ---: | ---: | ---: | ---: |
| One block of 2 names | 4.34 (4.19 to 4.57) | 4.34 (4.28 to 4.53) | 4.29 (3.99 to 4.60) | 4.35 (4.09 to 5.31) |
| One block of 32 names | 25.11 (24.67 to 25.14) | 18.76 (18.20 to 19.15) | 11.67 (11.35 to 12.02) | 11.35 (11.25 to 12.02) |
| 8 blocks of 32 names in a chain | 206.16 (205.39 to 210.23) | 142.53 (142.26 to 144.94) | 69.64 (68.61 to 69.95) | 67.71 (66.14 to 68.02) |
| 8 blocks of 2 names in a chain | 11.34 (10.95 to 11.56) | 11.22 (11.02 to 11.49) | 9.93 (9.73 to 10.54) | 8.62 (8.14 to 9.07) |
| 33 blocks of 2 names in a chain | 131.88 (131.31 to 132.40) | 123.12 (122.66 to 125.61) | 108.76 (107.56 to 109.52) | **20.66 (19.95 to 21.01)** |
| The same, one answer wanted | 8.69 (8.35 to 8.87) | 8.62 (8.51 to 8.89) | 8.90 (8.50 to 9.24) | 8.70 (8.37 to 9.60) |
| 32 blocks of 2 names in a full tree | 32.35 (31.76 to 33.35) | 31.01 (30.64 to 31.83) | 26.02 (25.57 to 26.46) | 19.91 (19.45 to 20.18) |
| 32 decisions, one block of 2 names | 10.62 (10.32 to 11.20) | 9.87 (9.50 to 10.77) | 8.89 (8.41 to 9.43) | 8.91 (8.80 to 9.20) |
| 32 decisions, 8 blocks of 2 names | 45.09 (44.74 to 45.37) | 41.19 (40.63 to 42.16) | 33.00 (32.43 to 33.67) | 12.21 (11.78 to 12.52) |
| 32 decisions, one block of the newest name | **5.82 (5.57 to 6.05)** | 8.92 (8.61 to 9.23) | 8.88 (8.64 to 9.21) | 8.95 (8.67 to 9.33) |

Without shared bits the differences are small: 33 to 28 ms for the eight blocks of 32 names, and 13 to 9 for the 33 blocks. All cases are in `times.txt`, all rounds in `raw.csv`, with four columns. A case's name has commas and stands in quotes.

**Two gains, for two shapes.** Taking the price from the index helps blocks with many names. Handing the index down helps plans with many splits or decisions, and is all of the gain there.

**Memory.** Handed down allocates more than the list where the names of a block are many (1.6% for eight blocks of 32) and less than the list for the 33 blocks (48.3 against 50.0 MB). For the newest of 32 decisions it allocates three times as much. The live data that a collection saw stays below 0.7 MB, by GHC's `-t`, which depends on when a collection runs. Four processors, no other work of mine, a load of 1.00 before the start.

## 6. A correction to an earlier record

The header of `agda/ca29j/raw.csv` had four names for five columns. I corrected that line to `plan,target,engine,round,milliseconds`, which is what CA29J's `run.py` writes. No sample is changed. The coordinator asked for it after the review in PR 1202.

## 7. Limits

- The proved counts leave laziness out. The program does less.
- The conditions and the price are made in one pass, so a caller who wants only the price of a block may still build a part of the conditions.
- An index lives as long as the reader's work. A saved cursor would have to save it or make it anew; this step has no stored format.
- The plans have at most 33 blocks and 32 names in a block. Names have up to 71 bits.

## 8. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=087b1f369ed54d39dcb70968ec6951830119a4de agda/scripts/check.sh` | Passed, all twelve parts, in one tree with the files of CA30G and CA30J, which share nothing with these. The parts were run separately on one machine, up to three at a time |
| `agda/caf2/run.sh roots $(cat agda/ca30i/roots.txt)` | Passed. The five modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca30i/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the steps. **Measured:** the times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.
