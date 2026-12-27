# Report: step CA26D (count only distinct extensions of one block)

26 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA26.md` (PR 975), CA26D · Trace [`doc/trace/CA26D.md`](../trace/CA26D.md) · Base `aa683e36` · Sources [`agda/clients/CA26D/`](../../agda/clients/CA26D), [`agda/test/refused/CA26D/`](../../agda/test/refused/CA26D), [`agda/ca26d/`](../../agda/ca26d)

## 1. Answer

**The number of different tuples that some chosen positions of a block show, over all its solutions, is 2^c, or 0 if no row passes.** Here c is the number of free classes that a chosen position depends on, once the store knows the guards, the earlier decisions and the repeated keys. One start of the solver and one walk over the store give c. No solution and no tuple is made.

**Three numbers are kept apart:**

| Number | Value | Counts |
| --- | --- | --- |
| **Tuples** | 2^c | Different values of the chosen positions |
| Solutions | 2^(c + h) | Consistent rows that pass the guards; h is the number of free classes that no chosen position depends on |
| Assignments | 2^(c + h) · w | The caller's assignments that win; w is CA23F's factor for the requested keys that the block doesn't draw |

A caller that asks for more keys changes w only. A free position that isn't chosen changes h only.

**Compared with the landed ways,** for 12 free keys of which 8 are chosen: this takes 1 solver start, CA21J's prefixes take 1,022, and the exhaustive way lists 4,096 rows for 256 tuples.

## 2. How it works

`block-store` solves CA19B's `told` together with the guards. `aged-choice` turns the chosen positions into names of that store. CA24K's `classes` walks over the store from the newest name to the oldest: a defined name is replaced by its definition, and a free name doubles the number if a chosen coordinate mentions it. `hidden` is the same walk for the other free names.

| Module | Content |
| --- | --- |
| `Count` | The part that runs: `different-tuples`, and `counted` with the three factors. No proof |
| `Listed` | The exhaustive way, as the specification: list the solutions, show the chosen positions, keep each tuple once |
| `Exact` | The theorems |
| `Controls` | Closed cases, and wrong ways to count |
| `Program` | What the compiled comparison prints. Not in the verified core |

**CA24K's power isn't used.** Compiled, its `twice^` makes each half anew and needs as many additions as its result says: 16,383 for the 12 free keys below, in a first version of this step. `double^` needs c steps and is proved equal to it.

## 3. What is proved

For all keys, decisions, guards and choices of positions, repeated ones included:

| Statement | Name |
| --- | --- |
| The specification's list has the tuples of the consistent rows that pass, and no others | `tuple-exact` |
| **Its length is the number computed here** | `number-exact` |
| Any other list with each of these tuples once is as long | `any-list` |
| **The runtime's search shows as many different tuples, and is exhausted, once the block's open keys are paid** | `paid-search` |
| With fewer units it shows none, and is cut | `stopped-search` |
| The number doesn't depend on what the caller asks for | `same-number` |
| The solutions are 2^(c + h) | `solutions-exact` |
| **The assignments are CA23F's final number,** if the request names the block's open keys | `assignments-exact` |

The number is known before any unit is paid. It says nothing about the search's status, which stays that of the runtime: a stopped block is cut also where the number is 0.

## 4. Controls

Three positions a, b, c with keys x, y, z that the caller asks for. Each row is checked both ways, by the walk and from lists.

| Chosen | Guards | Tuples | Solutions | Assignments | Name |
| --- | --- | ---: | ---: | ---: | --- |
| a | None | **2** | 8 | 8 | `unselected` |
| a, c | None | 4 | 8 | 8 | `unselected` |
| a, c | a = b, b = c, so a = c through b | **2** | 2 | 2 | `through-hidden` |
| a, c | a ≠ c | **2** | 4 | 4 | `complement` |
| a, a | None | 2 | 8 | 8 | `same-place` |
| None | None | **1** | 8 | 8 | `nothing-chosen` |
| None | a = b and a ≠ b | **0** | 0 | 0 | `nothing-chosen` |
| a, c, with x for both | None | **2** | 4 | 8 | `repeated` |
| a, c, with x for both | a ≠ c | 0 | 0 | 0 | `repeated` |
| a, c; x was decided | None | 2 | 4 | 4 | `decided-key` |
| a, c; the caller asks for a fourth key | a = b | **4** | 4 | **8** | `outside-keys` |

A block without positions has one tuple, or none if a guard on constants is false (`no-position`). The search shows nothing for 2 units and 2 tuples for 3, from 8 answers (`searched`). 2^64 tuples are computed inside Agda (`large`).

**The negative control for the assignments:** if the request leaves out the block's key z, the walk says 8 and the table has 4 (`short-request`, `not-asked`). The tuples and the solutions are right there too.

| Wrong account | It gives | Right | Refused file |
| --- | ---: | ---: | --- |
| One factor for each chosen position | 4 | 2 | `CoordinatesCounted` |
| The solver isn't told about repeated keys | 4 | 2 | `KeysForgotten` |
| The caller's other keys count | 8 | 4 | `OutsideCounted` |
| A contradiction has the empty tuple | 1 | 0 | `ContradictionAsOne` |

Each has an accepted twin. I also put six faults into copies of `Count`: keys and decisions not told, one tuple for a contradiction, a shown class counted as hidden too, a definition not followed, the earlier decisions left out of w, and a wrong coordinate. Agda refuses the proofs for each.

## 5. Compiled

[`agda/ca26d/run.py`](../../agda/ca26d/run.py) compares the program with an account in Python that tries every assignment. **6,000 requests agree** in all three numbers, with blocks of up to six positions over five keys. The exhaustive way and CA21J's prefixes give the same numbers of tuples.

| Among them | Requests |
| --- | ---: |
| No row passes | 2,869 |
| A key is repeated | 2,987 |
| A drawn key was decided before | 1,640 |
| Fewer tuples than solutions | 1,273 |
| No position chosen, possible or not | 1,922 |

One factor for each chosen position is wrong at 4,623 requests, so the comparison would notice it.

**What one request enters,** by GHC's own counting, for one block of 12 keys, the first positions chosen. "Pairs" means that positions 1 and 2 are equal, 3 and 4, and so on.

| Guards | Chosen | Tuples | Solver starts: here, prefixes, list | Steps along the store: here, prefixes | Rows made by the list, in part or whole |
| --- | ---: | ---: | --- | --- | ---: |
| None | 1 | 2 | 1, 6, 1 | 0, 72 | 4,095 |
| None | 4 | 16 | 1, 62, 1 | 0, 3,018 | 4,095 |
| None | 8 | 256 | 1, 1,022, 1 | 0, 87,570 | 4,095 |
| Pairs | 4 | 4 | 1, 38, 1 | 36, 3,028 | 189 |
| Pairs | 8 | 16 | 1, 182, 1 | 36, 20,292 | 189 |
| All equal | 8 | 2 | 1, 62, 1 | 66, 7,666 | 23 |
| A contradiction | 8 | 0 | 1, 2, 1 | 78, 156 | 0 |
| Pairs, of 40 keys | 40 | 1,048,576 | 1; not tried by the others | 400 | |

The walk makes no row and no tuple. It looks at a coordinate 144 times for 8 free positions of 12, and 800 times in the last row. The prefixes start the solver twice for each question.

**Times** in milliseconds for 100 equal requests in one new process: median (least to most) of seven rounds after a warm-up. A process without a request takes 3.96 (3.85 to 4.49).

| Guards | Chosen | Here | Prefixes | List |
| --- | ---: | ---: | ---: | ---: |
| None | 1 | 6.95 (6.59 to 7.56) | 8.00 (7.63 to 8.40) | 289.95 (285.64 to 371.39) |
| None | 4 | 7.80 (7.40 to 13.89) | 29.42 (28.07 to 31.46) | 697.00 (690.09 to 715.06) |
| None | 8 | **8.55** (8.15 to 11.84) | 479.17 (476.85 to 731.47) | 1,509.56 (1,463.71 to 1,543.07) |
| Pairs | 8 | 9.20 (9.14 to 9.90) | 108.73 (107.10 to 109.91) | 19.66 (18.85 to 20.28) |
| All equal | 8 | 9.01 (8.87 to 9.45) | 45.91 (45.38 to 73.78) | 8.56 (8.14 to 9.30) |
| A contradiction | 8 | 8.55 (8.01 to 12.83) | 8.68 (8.25 to 13.43) | 8.51 (8.13 to 9.55) |
| Pairs, of 40 keys | 40 | 68.80 (68.53 to 111.75) | | |

Where the block has only two solutions the list is as fast, and the ranges overlap. For no guard and 8 chosen positions, the 100 requests allocate 11 MB here, 2.6 GB with prefixes and 3.3 GB with the list. The most live data that a collection saw is under 0.2 MB here and 2.9 MB for the list. All rows are in `times.txt`, all rounds in `raw.csv`. Four processors, no other work of mine, a load of 0.76 before the start.

## 6. Limits

- **One block only.** Two blocks of a plan may show the same tuple, and their numbers can't be added. A split's sides have different routes, and the tuple may not show the split.
- The guards are equalities and disequalities. With a disjunction the number needn't be a power of two.
- The number doesn't say which tuples there are, and gives no tuple's number of solutions. That all have equally many is a question of CA26T.
- The coordinates are positions of the block. A result that a program computes from its row can have fewer values.

**Recommendation:** where a caller wants the number of different partial results of one block, use this in place of a list or of prefixes. Nothing is proposed for the shared code. One thing for later: CA24K's `power` is a specification, and compiled code should use `double^`.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=aa683e364f5bcb4fb99c9f21cb377e7c0590e88b agda/scripts/check.sh` | Passed. The nine parts were run one or a few at a time, since the machine restarted during the first run; the parts that had passed weren't repeated. The part `routes` ran out of memory beside others and passed alone. The four refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca26d/roots.txt)` | Passed. The four modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca26d/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the entries. **Measured:** the times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.
