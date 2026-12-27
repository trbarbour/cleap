# Report: step CA27D (index first positions by key)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA27.md` (PR 1016), CA27D · Trace [`doc/trace/CA27D.md`](../trace/CA27D.md) · Base `d4b040b4e08da41f331411834f5893cb8300a5ec` · Sources [`agda/clients/CA27D/`](../../agda/clients/CA27D), [`agda/test/refused/CA27D/`](../../agda/test/refused/CA27D), [`agda/ca27d/`](../../agda/ca27d)

## 1. Answer

**One pass over a block's positions is enough, with one question to an index for each position and one write for each different open key.** The conditions that it gives hold of the same rows as CA19B's `told`, and the solver lists the same rows in the same order. This is proved for all keys, decisions and guards.

**No two names are compared with each other.** A name is a word of bits, and the index is a trie over these bits. A question compares at most the bits of its own name and one more, however many names there are.

**The index is small:** at most two nodes for each different open key and each decision, and no more bits in its labels than these names have. The four names 2^20 to 2^23 need 7 nodes with 21 bits. A table up to the largest one would have more than eight million places.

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
| The writes compare at most the length of each different open name and one, and make at most two nodes more than its length | `writing-≤`, `making-≤` |
| **The finished index has at most 2(d + p) nodes** | `nodes-≤` |
| Its labels have at most as many bits as the d open names and the p decided ones | `bits-≤` |

Repeated decided keys are covered: each position with such a key gets the bit, and no variable is involved. A key that was decided twice has its newest bit, as in the runtime.

By `same-rows`, all that CA19B proves of its list holds for this one, for every fuel, with the order, the repeated rows and the status that the runtime shows. The price is asked before the solver and doesn't change.

The counts of `Cost` are counts of the definitions. They say nothing about time. The step to compiled code is section 5.

## 4. Controls

**By hand,** for the keys x, y, x, x: the first x is linked to the third and fourth position. With x decided all three get the bit. With y decided it gets its bit, and the links stay (`by-hand`).

**At each prefix** of x, y, x: y isn't known after one position, and is at the second place after two (`at-each-prefix`).

**Counts for eight positions, and four spaced names:**

| Keys | CA19B's conditions | Here | Writes | Bits compared by questions | Nodes | Bits kept |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| One name | 28 | 7 | 1 | 14 | 1 | 1 |
| The names 1 to 8 | 0 | 0 | 8 | 16 | 11 | 2 |
| 2^20, 2^21, 2^22, 2^23 | 0 | 0 | 4 | 66 | 7 | 21 |

| Wrong account | Refused file |
| --- | --- |
| An index without the decisions | `PresetsForgotten`: 4 rows, not 2 |
| A decided key is told at its first position only | `ToldOnce`: its second position is free |
| The index knows a key before its position | `PrefixAhead` |
| A later position takes the place of the first | `LastPlace` |

Each has an accepted twin beside it. I also put eight faults into copies of the modules: the oldest decision wins, a new key isn't remembered, a condition is left out, a later position replaces the first, a condition says "different", the decisions are left out, and two wrong counts. Agda refuses the proofs for each.

## 5. Compiled

[`agda/ca27d/run.py`](../../agda/ca27d/run.py) compares the program with an account in Python that tries every row and describes the trie by the set of its names and the points where two of them part. **5,000 requests agree** in the index after each prefix, in the ordered rows by the index and by CA19B's conditions, and in all eight numbers. The bounds of section 3 hold in each. The blocks have up to seven positions. In 1,943 a key has three places or more, 2,255 draw a decided key, 753 decide a key both ways, 1,623 have a name above a million, and 1,888 have no row. An index without the decisions gives other rows in 1,461, so the comparison would notice it.

**What one request enters,** by GHC's own counting, for 128 positions without a guard:

| Keys | Steps that compare names: CA19B, here | Conditions: CA19B, here | Steps along the solver's store: CA19B, here |
| --- | --- | --- | --- |
| One key | 16,256, **254** | 8,128, 127 | 1,032,256, **8,128** |
| 8 keys in turns | 14,488, 467 | 960, 120 | 111,840, 7,260 |
| 1 to 128 | 15,607, **1,328** | 0, 0 | 0, 0 |
| Multiples of 2^20 | 178,167, 6,388 | 0, 0 | 0, 0 |
| 2^0 to 2^127 | 349,504, 16,129 | 0, 0 | 0, 0 |
| One key, decided | 16,512, 256 | 8,256, 128 | 1,056,768, 8,256 |
| 1 to 128, all decided | 32,119, 1,617 | 128, 128 | 8,256, 8,256 |

A step compares one bit, in a name or in a label. The questions and the writes are counted together here. A write that no later question needs isn't made, since the program is lazy.

**Times** in milliseconds for 20 equal requests in one new process: median (least to most) of seven rounds after a warm-up, the order mixed. A process without a request takes 3.87 (3.75 to 4.04).

| Keys | Conditions alone: CA19B | Here | With the solver: CA19B | Here |
| --- | ---: | ---: | ---: | ---: |
| One key | 185.49 (181.96 to 190.88) | **5.43** (5.05 to 6.01) | 9,110.13 (8,943.10 to 9,635.59) | **64.35** (63.14 to 68.91) |
| 8 keys in turns | 17.10 (16.85 to 18.22) | 5.80 (5.72 to 5.93) | 1,035.62 (1,004.42 to 1,054.42) | 67.19 (66.96 to 71.91) |
| 1 to 128 | 13.64 (13.31 to 14.17) | **7.10** (6.38 to 7.33) | 13.64 (13.15 to 13.94) | 7.11 (6.88 to 7.36) |
| Multiples of 2^20 | 51.09 (50.42 to 51.27) | 10.66 (10.23 to 11.00) | 50.95 (50.32 to 52.89) | 10.67 (10.51 to 10.89) |
| 2^0 to 2^127 | 102.98 (102.41 to 105.22) | 22.97 (22.06 to 23.99) | 103.19 (101.91 to 109.10) | 22.83 (22.46 to 23.48) |
| One key, decided | 178.78 (169.77 to 183.85) | 5.37 (5.18 to 5.47) | 9,205.29 (9,116.04 to 9,375.00) | 60.67 (59.86 to 62.95) |
| 1 to 128, all decided | 22.34 (21.77 to 22.67) | 9.09 (8.19 to 9.44) | 81.85 (81.08 to 84.83) | 64.48 (63.92 to 65.19) |

"Conditions alone" asks for their number, which includes building the index and leaves out writing the variables. Reading the request is part of each time. In all 14 pairs the slowest run with the index is faster than the fastest run with CA19B's conditions.

**Memory.** For one key with the solver the 20 requests allocate 331 MB instead of 42 GB. The index allocates less for all keys but the names 2^0 to 2^127, where it is 67 MB against 61 MB. There each name lies below all the shorter ones in the trie, so a write copies up to 128 nodes. The most live data that a collection saw is at most 0.18 MB with the index and 12.4 MB with CA19B's conditions. This is what GHC reports with `-t`, and it depends on when a collection runs.

All rows are in `times.txt`, all rounds in `raw.csv`. Four processors, no other work of mine, a load of 0.82 before the start.

## 6. Limits

- **The cost depends on the lengths of the names.** Few names that are long and part late can cost more here than a comparison of each pair. I didn't time such a case.
- A position's variable is a unary number, so writing out n conditions takes a number of steps that grows with n². This is the same for CA19B and isn't changed.
- Where a block has few different open keys, a list of the names seen is simpler. CA19A's `added` works like that and has the same number of conditions. The index is worth its proof only for blocks with many different names.
- The store may define its names in another way than with CA19B's conditions. Only the rows are proved equal.
- CA19B and its users are unchanged. This is a private input of the solver.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=d4b040b4e08da41f331411834f5893cb8300a5ec agda/scripts/check.sh` | Passed. The parts were run separately on one machine, side by side with other checks |
| `agda/caf2/run.sh roots $(cat agda/ca27d/roots.txt)` | Passed. The four modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca27d/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the entries. **Measured:** the times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.
