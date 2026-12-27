# Report: step CA27D (index first positions by key)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA27.md` (PR 1016), CA27D · Trace [`doc/trace/CA27D.md`](../trace/CA27D.md) · Base `d4b040b4e08da41f331411834f5893cb8300a5ec` · Sources [`agda/clients/CA27D/`](../../agda/clients/CA27D), [`agda/test/refused/CA27D/`](../../agda/test/refused/CA27D), [`agda/ca27d/`](../../agda/ca27d)

## 1. Answer

**One pass over a block's positions is enough, with one question to an index for each position and one write for each different open key.** The conditions that it gives hold of the same rows as CA19B's `told`, and the solver lists the same rows in the same order. This is proved for all keys, decisions and guards.

**No two names are compared with each other.** A name is a word of bits, and the index is a trie over these bits. A question compares at most the bits of its own name and one more, however many names there are.

**The index is small:** at most two nodes for each different open key and each decision, and no more bits in its labels than these names have. The four names 2^20 to 2^23 need 7 nodes with 21 bits. A table up to the largest one would have more than eight million places.

**The gain is in blocks with many different keys.** When this step began, CA19B told every pair of places with one key. CA28A has changed that: CA19B now has one link for each later place, as many conditions as here. Against that, 128 different names take 1.7 to 5 times as long as with the index, and blocks of few names gain nothing. Below, "all pairs" are the earlier conditions (`CA26E.Pairs.told`), and "CA19B" is CA19B as it is now.

## 2. How it works

The index gives a term for a key: the bit, if it was decided, or else the variable of its first position.

| What the index says | Condition | Index |
| --- | --- | --- |
| A term | The term equals this position's bit | Stays |
| Nothing | None | The key gets the variable of this position |

It starts with the decisions, the newest one last, so that it counts. The trie is CA11C's, with compressed paths.

| Module | Content |
| --- | --- |
| `Index` | The part that runs: `built` gives the conditions and the finished index, `solved-by-index` the rows; the two queries; the index at each prefix. No proof |
| `Exact` | The invariant, the queries, the rows |
| `Cost` | Counts and bounds |
| `Controls` | Closed cases, and what goes wrong |
| `Program` | What the compiled comparison prints. Not in the verified core |

## 3. What is proved

For all blocks, decisions and guards. With n positions, d different open keys and p decisions:

| Statement | Name |
| --- | --- |
| **After any k positions the index says of every key:** the decided bit, or else the first of these k positions that has it, or nothing | `every-prefix` |
| The one pass ends with the index of all positions | `pass-after`, `index-right` |
| The preset query gives what was decided; the other one gives the first position of an open key | `preset-right`, `first-right` |
| That position has the key, and none before it does; "nothing" is said only if no position has it | `first-is` |
| **The conditions hold of exactly the rows of which CA19B's hold** | `indexed-right`, `same-models` |
| **The solver's list is CA19B's list,** with its order | `same-rows` |
| Writes for positions = d, which is the price of the draws | `writes-exact` |
| Conditions + writes = n | `conditions` |
| The questions compare at most the length of each position's name and one, summed over the positions; so n(L + 1) if no name has more than L bits | `asking-≤`, `asking-within` |
| The writes take at most twice the length of each different open name and one more step along it, the copy of a parted label included. They make at most two nodes more than its length | `writing-≤`, `making-≤` |
| **The finished index has at most 2(d + p) nodes** | `nodes-≤` |
| Its labels have at most as many bits as the d open names and the p decided ones | `bits-≤` |

Repeated decided keys are covered: each position with such a key gets the bit, and no variable is involved. A key that was decided twice has its newest bit, as in the runtime.

By `same-rows`, all that CA19B proves of its list holds for this one, for every fuel, with the order, the repeated rows and the status that the runtime shows. The price is asked before the solver and doesn't change.

The counts of `Cost` are counts of the definitions. They say nothing about time. The step to compiled code is section 5.

## 4. Controls

**By hand,** for the keys x, y, x, x: the first x is linked to the third and fourth position. With x decided all three get the bit. With y decided it gets its bit, and the links stay (`by-hand`).

**At each prefix** of x, y, x: y isn't known after one position, and is at the second place after two (`at-each-prefix`).

**Counts for eight positions, and four spaced names:**

| Keys | Conditions of all pairs | Here, and in CA19B | Writes | Bits compared by questions | Nodes | Bits kept |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| One name | 28 | 7 | 1 | 14 | 1 | 1 |
| The names 1 to 8 | 0 | 0 | 8 | 16 | 11 | 2 |
| 2^20, 2^21, 2^22, 2^23 | 0 | 0 | 4 | 66 | 7 | 21 |

With 2^20 decided and 2^21 open, the question compares 21 bits. The write compares them again and takes 21 steps to copy the 20 shared ones, 42 in all (`parted`).

| Wrong account | Refused file |
| --- | --- |
| An index without the decisions | `PresetsForgotten`: 4 rows, not 2 |
| A decided key is told at its first position only | `ToldOnce`: its second position is free |
| The index knows a key before its position | `PrefixAhead` |
| A later position takes the place of the first | `LastPlace` |

Each has an accepted twin beside it. I also put eight faults into copies of the modules: the oldest decision wins, a new key isn't remembered, a condition is left out, a later position replaces the first, a condition says "different", the decisions are left out, and two wrong counts. Agda refuses the proofs for each.

## 5. Compiled

[`agda/ca27d/run.py`](../../agda/ca27d/run.py) compares the program with an account in Python that tries every row and describes the trie by the set of its names and the points where two of them part. **5,000 requests agree** in the index after each prefix, in the ordered rows by the index and by CA19B's conditions, in whether a row is left, also with all pairs, and in the numbers. The bounds of section 3 hold in each. The blocks have up to seven positions. In 1,943 a key has three places or more, 2,255 draw a decided key, 753 decide a key both ways, 1,623 have a name above a million, and 1,888 have no row. An index without the decisions gives other rows in 1,461, so the comparison would notice it.

**What one request enters,** by GHC's own counting, for 128 positions without a guard:

| Keys | Steps that compare names: all pairs, CA19B, here | Conditions: all pairs, CA19B, here | Steps along the solver's store: all pairs, CA19B, here |
| --- | --- | --- | --- |
| One key | 16,256, 254, 254 | 8,128, 127, 127 | 1,032,256, 8,128, 8,128 |
| 8 keys in turns | 14,488, 1,123, **470** | 960, 120, 120 | 111,840, 7,260, 7,260 |
| 1 to 128 | 15,607, 15,607, **1,360** | None | None |
| Multiples of 2^20 | 178,167, 178,167, **6,440** | None | None |
| 2^0 to 2^127 | 349,504, 349,504, **16,255** | None | None |
| One key, decided | 16,512, 256, 256 | 8,256, 128, 128 | 1,056,768, 8,256, 8,256 |
| 1 to 128, all decided | 32,119, 32,119, **1,681** | 128, 128, 128 | 8,256, 8,256, 8,256 |

A step compares one bit, in a name or in a label. The questions and the writes are counted together here, and so are the steps that copy the shared bits when a write parts a label from a name (3 to 126 of them in these cases). A write that no later question needs isn't made, since the program is lazy.

**Times** in milliseconds for 20 equal requests in one new process: median (least to most) of seven rounds after a warm-up, the order mixed. A process without a request takes 3.64 (3.57 to 3.85).

| Keys | Conditions alone: all pairs | CA19B | Here |
| --- | ---: | ---: | ---: |
| One key | 173.87 (170.48 to 179.36) | 5.17 (5.10 to 5.99) | 5.13 (4.88 to 5.36) |
| 8 keys in turns | 16.94 (16.59 to 17.31) | 6.00 (5.70 to 6.13) | 5.66 (5.23 to 5.97) |
| 1 to 128 | 12.97 (12.65 to 13.21) | 11.38 (11.23 to 11.76) | **6.67** (6.43 to 6.85) |
| Multiples of 2^20 | 50.28 (49.71 to 50.69) | 52.46 (51.73 to 53.03) | **10.36** (10.03 to 10.74) |
| 2^0 to 2^127 | 100.83 (99.79 to 101.62) | 98.20 (96.91 to 99.48) | **22.42** (21.69 to 22.87) |
| One key, decided | 168.59 (163.31 to 173.46) | 5.26 (5.00 to 5.47) | 5.17 (5.00 to 5.71) |
| 1 to 128, all decided | 21.03 (20.76 to 21.44) | 18.88 (18.30 to 19.42) | **8.34** (8.18 to 8.45) |

| Keys | With the solver: all pairs | CA19B | Here |
| --- | ---: | ---: | ---: |
| One key | 8,822.92 (8,713.18 to 8,984.48) | 62.41 (61.35 to 63.19) | 62.36 (62.09 to 63.52) |
| 8 keys in turns | 977.90 (962.65 to 993.75) | 65.61 (64.77 to 66.77) | 65.44 (64.46 to 65.86) |
| 1 to 128 | 13.17 (12.93 to 13.56) | 11.40 (10.93 to 11.58) | **6.73** (6.55 to 7.07) |
| Multiples of 2^20 | 50.44 (49.64 to 50.64) | 52.60 (51.98 to 53.89) | **10.31** (10.06 to 10.48) |
| 2^0 to 2^127 | 101.29 (100.13 to 104.70) | 98.53 (95.25 to 100.57) | **22.59** (21.65 to 23.32) |
| One key, decided | 8,790.93 (8,716.13 to 8,908.24) | 62.68 (61.50 to 63.58) | 58.76 (58.65 to 59.51) |
| 1 to 128, all decided | 78.83 (77.67 to 81.25) | 72.44 (72.07 to 73.17) | **62.66** (62.06 to 63.77) |

"Conditions alone" asks for their number, which includes building the index and leaves out writing the variables. Reading the request is part of each time. For one open key and for 8 keys in turns the index and CA19B can't be told apart: the ranges overlap. For the different names the slowest run with the index is faster than the fastest one with CA19B's conditions. In no case is the index slower.

**Memory.** The index allocates more than CA19B's conditions for different names: 7.0 MB against 5.2 MB for 1 to 128, and 67 MB against 46 MB for 2^0 to 2^127, where each name lies below all the shorter ones in the trie, so that a write copies up to 128 nodes. With one key and the solver both allocate 331 MB, and all pairs 42 GB. The most live data that a collection saw is under 0.3 MB for both. This is what GHC reports with `-t`, and it depends on when a collection runs.

All rows are in `times.txt`, all rounds in `raw.csv`. Four processors, no other work of mine, a load of 0.96 before the start.

## 6. Limits

- **The cost depends on the lengths of the names.** Few names that are long and part late can cost more here than a comparison of each pair. I didn't time such a case.
- A position's variable is a unary number, so writing out n conditions takes a number of steps that grows with n². This is the same for CA19B and isn't changed.
- Where a block has few different open keys, a list of the names seen is simpler and as fast. CA19B works like that now. The index is worth its proof only for blocks with many different names.
- The store may define its names in another way than with CA19B's conditions. Only the rows are proved equal.
- CA19B is unchanged by this step. The index is a private input of the solver.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=d4b040b4e08da41f331411834f5893cb8300a5ec agda/scripts/check.sh` | Passed. The parts were run separately on one machine, side by side with other checks. After CA19B changed, the program and the controls were adapted, and their modules, the refused files and section 5 checked again |
| `agda/caf2/run.sh roots $(cat agda/ca27d/roots.txt)` | Passed. The four modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca27d/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the entries. **Measured:** the times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.
