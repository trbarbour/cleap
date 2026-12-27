# Report: step CA26T (equally many solutions for each possible prefix)

27 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA26.md` (PR 975), CA26T · Trace [`doc/trace/CA26T.md`](../trace/CA26T.md) · Base `6e98e1c3dd945540de99df884d82dddcf21c889b` · Sources [`agda/clients/CA26T/`](../../agda/clients/CA26T), [`agda/test/refused/CA26T/`](../../agda/test/refused/CA26T), [`agda/ca26t/`](../../agda/ca26t)

## 1. Answer

**Yes: all possible prefixes of a block have equally many solutions,** for conditions that say of two bits that they are equal or different, or of one bit what it is. The number is 2^e, and e is read once off the block's store. This is proved for all keys, earlier decisions, conditions and fuel.

A prefix is what a path has decided when its fuel is used up. All prefixes of one block decide the same keys. That is what the proof needs: which bits were decided doesn't matter.

**So CA25D's direct count is CA25E's count of feasible prefixes times 2^e.** At a stopped block CA25E's lower number misses exactly this factor.

**Selection can skip whole prefixes.** The k-th assignment is found by subtracting 2^e times the weight for each possible prefix before it. Only solutions of one prefix are made.

**But skipping isn't worth its price for a single block.** It asks the solver once or twice for each prefix that it passes. CA26F reaches the same solution with one start of the solver and is faster in every case that was timed (section 5). The equal numbers are the useful result, and not this way to select.

**With a disjunction it fails.** For "a or b" on three bits, a false leaves 2 rows and a true leaves 4.

## 2. How it works

| Module | Content |
| --- | --- |
| `Prefixes` | The part that runs: `paid`, `possible`, `open-after`, `selected`. No proof |
| `Fibre` | In CA13H's store: all tuples of a selection have equally many rows, or none |
| `Same` | A block under decisions is such a tuple, of the positions whose key is decided |
| `Paid` | The prefixes are the ends of the bounded search, and cut the block's list into consecutive parts |
| `Exact` | The theorems for a caller |
| `Controls` | Closed cases, and what goes wrong |
| `Program` | What the compiled comparison prints. Not in the verified core |

`open-after` counts the free names of the block's store that no decided position depends on. CA24K counts the others. This takes one start of the solver and makes no row.

## 3. What is proved

For a block with any keys, earlier decisions δ, conditions and fuel f:

| Statement | Name |
| --- | --- |
| **Each possible prefix has 2^e solutions** | `uniform-prefixes` |
| Decisions about the same keys leave equally many solutions, or none | `same-keys`, `none-or-all` |
| The prefixes are where the bounded search ended, in its order | `paid-ends`; `all-stopped` if the fuel is short |
| The solutions under the prefixes, one prefix after the other, are the block's solutions in their order, **for any test of a row** | `split-rows`, `split-solved` |
| Impossible prefixes can be left out | `possible-rows` |
| **CA25D's `solutions` is the number of possible prefixes times 2^e** | `direct-by-prefixes`; `winners-by-prefixes` with the weight |
| CA25E counts these prefixes at a stopped block | `same-prefixes`, `lower-is` |
| **`selected w f δ k` is the k-th assignment, for every k,** if each solution stands for w of them | `selected-exact` |

`selected-exact` doesn't ask what the w assignments are. For a request that covers the block they are the ways to fill the requested keys that the block doesn't draw (CA23F's `per-row`).

**A consequence for CA25E:** to know how many prefixes are possible, no question for each prefix is needed. By `direct-by-prefixes` the number is 2^c / 2^e, with CA25D's c and this e, and one start of the solver for each.

## 4. Controls

Three names a, b, c, drawn in this order.

| Conditions | Fuel | Possible prefixes | Solutions for each | All |
| --- | ---: | ---: | ---: | ---: |
| a = b | 0 | 1 | 4 | 4 |
| a = b | 1 | 2 | 2 | 4 |
| a = b | 2 | 2 of 4 | 2 | 4 |
| a = b | 3 | 4 of 8 | 1 | 4 |
| a ≠ c | 1 | 2 | 2 | 4 |
| a is 1 | 1 | 1 of 2 | 4 | 4 |
| a = b, and a was decided before | 1 | 1 of 2 | 2 | 2 |
| a = b and a ≠ b | 1 | 0 | None | 0 |

With a repeated key, and with a request that has a key more than the block, see `more` and `beside`.

**Where it fails:**

| Case | Numbers | Name |
| --- | --- | --- |
| "a or b", a paid | 2 rows and 4 rows. Skipping by 2 or by 4 loses rows | `not-alike`, `rows-lost` |
| Prefixes that decide different keys | 4 solutions after a, 2 after a and b | `other-keys` |
| A weight that depends on the solution: 3 if a, else 1 | 4 and 12 assignments, from 2 to 4 solutions each | `uneven-weights` |
| Impossible prefixes skipped as if they had solutions | Row 2 of `a = b` isn't found | `impossible-kept` |

The disjunction fails only in the numbers. Its rows are still cut into consecutive parts by the prefixes.

| Wrong account | Refused file |
| --- | --- |
| An impossible prefix has as many solutions as the others | `EveryPrefixAlike`: 0, not 2 |
| Skipping goes through all prefixes | `ImpossibleSkipped` |
| "a or b" leaves equally many rows | `DisjunctionAlike`: 2 and 4 |
| Possible prefixes are counted for solutions | `PrefixesForSolutions`: 2, not 4 |
| Any weight is alike for all prefixes | `WeightsAlike`: 4 and 12 |

Each has an accepted twin beside it. I also put eight faults into copies of `Prefixes`: impossible prefixes kept, names counted when they are seen, one bit for both sides, the number not reduced, the paid keys forgotten in e, repeated keys not told, the weight left out, and stopped prefixes dropped. Agda refuses the modules for each.

## 5. Compiled

[`agda/ca26t/run.py`](../../agda/ca26t/run.py) compares the program with an account in Python that tries every row, sorts the rows by the paid keys' bits and never uses that prefixes are alike. **3,000 requests agree** in the three counts, in CA25E's count, in every assignment by skipping, and in one by CA19B's list and by CA26F's numbers. The blocks have up to six positions, three conditions and four units of fuel, and up to three assignments for a solution. In 193 there are several possible prefixes with several solutions each, 427 have possible and impossible prefixes, 1,718 repeat a key, and in 1,066 there is no solution. A program that skips impossible prefixes as if they had solutions gives other answers in 334. In 500 more requests the weight is zero, and no engine gives an assignment.

**One selection.** Milliseconds for five equal requests in one new process: median (least to most) of seven rounds after a warm-up, the order mixed. A process without a request takes 4.35 (4.03 to 4.58).

| Block, and which solution | Skipping | CA19B's list | CA26F's numbers |
| --- | ---: | ---: | ---: |
| 16 names, no condition, 8 paid, the last of 65,536 | 29.07 (28.56 to 31.29) | 18.08 (17.63 to 18.87) | **4.66** (4.38 to 5.58) |
| The same, 4 paid | 8.67 (8.47 to 8.84) | as above | as above |
| The same, 8 paid, the first | 5.46 (4.74 to 5.59) | 4.74 (4.30 to 6.92) | 4.61 (4.36 to 5.32) |
| Opposite neighbours, 8 paid, the last of 256 | 25.64 (24.10 to 25.85) | 5.38 (5.08 to 5.64) | **4.95** (4.76 to 5.43) |
| Halves equal, 8 paid, the last of 256 | 37.26 (36.32 to 58.89) | 5.79 (5.67 to 7.82) | **5.00** (4.81 to 5.39) |
| 40 names, 4 paid, number 15 · 2^36 of 2^40 | 16.51 (15.24 to 16.89) | Not tried | **5.69** (5.42 to 5.97) |

**Why skipping loses.** For the last solution with 8 units paid it starts the solver 258 times: once for e, once to ask each of the 256 prefixes, and once more for the rows of the last one. The list and CA26F start it once. Inside its prefix, skipping still goes through the solutions one by one, so the last solution of the 40 names is out of reach for it too.

**When it helps.** It beats the list where few prefixes stand for many solutions, as with 4 of 16 names paid. A caller who has asked about the prefixes already, as CA25E does, needs only one more start for the number and one for the rows.

**Memory.** The five requests allocate 77 MB by skipping, 121 MB by the list and 0.4 MB by CA26F for the first line. The most live data that a collection saw is under 0.1 MB in all cases. This is what GHC reports with `-t`, and it depends on when a collection runs.

All rows are in `times.txt`, all rounds in `raw.csv`. Four processors. My other checks were stopped during the run. The load of 3.05 that is recorded is the average of the minute before.

## 6. Limits

- One block. Two blocks of a plan can have different numbers, and a stopped split has none.
- The conditions of CA14C: a bit, equal, different. The proof uses that a form in the store has one name at most. Parity conditions with more names would also leave equally many solutions, but that isn't proved here.
- An external weight must be the same for each solution of the block.
- The order is that of the block's draws. The order of a request is CA26F's and CA25F's subject.
- `Fibre` proves for CA24K's tuples how many rows show each one. CA27E, not landed yet, builds these rows. Neither uses the other.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=6e98e1c3dd945540de99df884d82dddcf21c889b agda/scripts/check.sh` | Passed. The parts were run separately on one machine, side by side with other checks |
| `agda/caf2/run.sh roots $(cat agda/ca26t/roots.txt)` | Passed. The six modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca26t/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the numbers of solver starts. **Measured:** the times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.
