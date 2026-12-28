# Report: step CA30T (choosing between single and batch selection)

27 December 2026 · Claude for Timothy Barbour · Brief: CA30T in `doc/TASK-AGDA-CA30.md` · Trace [`doc/trace/CA30T.md`](../trace/CA30T.md) · Base `8171999636a5b5fc09b40614c4ffded8a405bb35` · Sources [`agda/clients/CA30T/`](../../agda/clients/CA30T), [`agda/test/refused/CA30T/`](../../agda/test/refused/CA30T), [`agda/ca30t/`](../../agda/ca30t)

## 1. Answer

**Yes, a switch is safe: whatever it chooses, the answers are the same** (`answers-exact`, `ways-agree`). There are three ways to answer a list of row numbers:

1. **Search:** CA30P's selection from the successful paths, one number after the other.
2. **One by one:** CA29G's selection from the solved blocks.
3. **Together:** CA30H's batch.

The first is right only if the request covers the plan, so choosing it needs a proof of that. The other two are right for every request.

**The switch itself costs almost nothing, but it is worth it mainly for small searches.** Medians in ms, for 257 numbers that are 128 neighbours, each twice and in no order, and then a miss:

| Plan | Search | One by one | Together | Rule without search | Rule with search |
| --- | --- | --- | --- | --- | --- |
| 256 keys, 2 blocks, 32 ends | 153 | 286 | 198 | 187 | **155** |
| 64 keys, 32 blocks, 512 ends | 385 | 64.2 | 32.1 | 31.2 | **31.9** |
| 64 keys, 4 blocks, 2^64 ends | can't be done | 167 | 106 | 105 | **109** |

**Between one by one and together, "always together" is nearly as good as the switch.** The switch gains only for many numbers that are very far apart: 3 to 7% of the time where the search isn't small, and more memory, 0.5 MB instead of 15 or 16. And it loses when a single number is far from the rest: 62 ms where the batch needs 35.

The definitions and theorems are in the verified core. No axiom, no change to earlier modules.

## 2. The rules

**A rule sees numbers and sizes, never answers.** `Way` has one constructor for each way, and the one for the search holds the proof of coverage. So a rule that chooses the search without that proof doesn't compile.

**`switched`, for every request.** It takes "together" if at most 32 of the numbers are rows, or if the distance between the lowest and the highest, times 65,536, is less than the number of rows. Otherwise "one by one". Numbers past the end don't count, since they cost nothing in a batch.

**`with-search`** first looks whether the search has at most 32 ends, and reads at most 33 of them. If so, and if there is a proof of coverage, it takes the search.

**`checked`** is for a caller without a proof. It looks for each key of the plan among the requested and decided ones, and makes the proof from that. It does so only if the search is small.

The three limits are arguments. The values above are called `usual`. **They were read off a first measurement of the same kinds of plans as in section 5,** so they aren't tested on anything independent.

## 3. What is proved

For every plan, request, list of earlier decisions, fuel and list of numbers:

| Statement | Name |
| --- | --- |
| **Each way gives the search's own successes with these numbers,** in the caller's order, with repeats, and nothing for a miss | `answers-exact` |
| Any two ways agree | `ways-agree` |
| So do both rules, with any limits, and the one that checks coverage itself | `switched-exact`, `with-search-exact`, `checked-exact` |
| **A miss doesn't change the choice,** wherever it stands | `miss-ignored` |
| The test for a small search is true just for lists of at most that many ends | `at-most-is` |

## 4. Controls

All ways and rules, with results written by hand: six numbers in no order, two of them twice, with a miss at the end (`in-any-order`); no number, and too little fuel (`nothing-there`); the choice just below and just at the limit, in another order, and with a miss (`choices`); four and five ends (`ends-held`); and the check on a plan with a key that is requested, decided before, or neither (`checks`).

**Two wrong ways to switch,** each with a passing neighbour and a file that Agda must refuse:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| **The search without a proof of coverage.** If the plan draws a key that isn't requested, its paths don't belong to single rows | `unchecked-fails`, `not-covered`, `Unchecked` | The request covers the plan |
| A number equal to the one before isn't answered again. The list is then too short | `merged-fails`, `Merged` | No number stands next to its equal |

**Tested by hand, not in CI.** Seven faults were put into copies of `Switch`, and Agda refused the proofs or the controls each time: a miss counted in the distance, numbers shifted by one, one end too many, the lower or the upper number taken wrongly, a wrong power of two for the paths, and the limit for few numbers off by one.

## 5. Compiled

[`agda/ca30t/run.py`](../../agda/ca30t/run.py) compares the program with an account in Python that makes every assignment and follows it on its own. **5,760 queries with 25,748 numbers agree** for the three ways and both rules, with limits of all sizes. 2,656 queries don't cover the plan, and there the program refuses the search. What the rules choose is worked out in Python a second time, and it agrees too. Each of the four outcomes occurs at least 401 times.

**Times with the usual limits.** Seven rounds after a warm-up, interleaved, a new process each time. Medians in ms for the whole process. The time of the best way is in bold, and the letter says what the rule with search chose.

| Plan | Numbers | Search | One by one | Together | Rule without search | Rule with search |
| --- | --- | --- | --- | --- | --- | --- |
| 64 keys, 1 block, 16 ends | 1 | **0.77** | 0.95 | 0.96 | 0.94 | 0.73 S |
| | 16 far apart | **1.04** | 2.32 | 2.28 | 2.35 | 1.03 S |
| | 128 neighbours twice, a miss | **7.43** | 11.8 | 10.7 | 10.9 | 7.27 S |
| | 256 far apart, a miss | **6.75** | 11.8 | 20.7 | 11.6 | 6.88 S |
| | 255 neighbours and row 0 | **7.05** | 11.8 | 14.6 | 11.5 | 7.56 S |
| | 1 row 256 times | **5.92** | 11.4 | 6.67 | 6.28 | 6.31 S |
| | 256 misses | 2.41 | 2.68 | **1.52** | 1.45 | 2.21 S |
| 256 keys, 2 blocks, 32 ends | 1 | **4.85** | 23.4 | 23.0 | 23.3 | 5.25 S |
| | 16 far apart | **11.8** | 38.1 | 40.9 | 41.2 | 10.9 S |
| | 128 neighbours twice, a miss | **153** | 286 | 198 | 187 | 155 S |
| | 256 far apart, a miss | **117** | 287 | 309 | 280 | 114 S |
| | 255 neighbours and row 0 | **153** | 284 | 279 | 277 | 151 S |
| | 1 row 256 times | **84.8** | 288 | 91.7 | 94.2 | 76.6 S |
| | 256 misses | **9.79** | 28.1 | 21.8 | 21.8 | 9.37 S |
| 64 keys, 32 blocks, 512 ends | 1 | **3.19** | 4.30 | 4.57 | 4.58 | 4.89 T |
| | 16 far apart | 17.8 | 8.81 | **7.81** | 7.58 | 7.30 T |
| | 128 neighbours twice, a miss | 385 | 64.2 | **32.1** | 31.2 | 31.9 T |
| | 256 far apart, a miss | 241 | 65.1 | **64.4** | 62.2 | 62.3 O |
| | 255 neighbours and row 0 | 382 | 65.4 | **35.4** | 62.9 | 62.2 O |
| | 1 row 256 times | **25.3** | 62.7 | 26.0 | 25.4 | 25.6 T |
| | 256 misses | 16.5 | 17.8 | **4.85** | 4.64 | 5.01 T |
| 64 keys, 4 blocks, 2^64 ends | 1 | – | 3.80 | **3.57** | 3.58 | 4.35 T |
| | 16 far apart | – | 17.1 | **15.6** | 14.9 | 15.3 T |
| | 128 neighbours twice, a miss | – | 167 | **106** | 105 | 109 T |
| | 256 far apart, a miss | – | **169** | 180 | 168 | 168 O |
| | 255 neighbours and row 0 | – | 168 | **116** | 166 | 168 O |
| | 1 row 256 times | – | 168 | **95.9** | 93.4 | 95.2 T |
| | 256 misses | – | 6.33 | **3.22** | 3.04 | 4.17 T |

S search, O one by one, T together. The search wasn't run for 2^64 ends, because it would not come to an end.

**Where each loses:**

- **The search,** when it has many ends: 385 ms instead of 32. With few ends it loses only for misses alone, because it adds up all paths for each miss.
- **One by one,** for neighbours, for repeats, and for misses.
- **Together,** for many numbers far apart: 20.7 ms instead of 11.8 with one block, and about 15 MB more live data in the two larger plans. With 32 blocks it loses no time.
- **The rule without search,** when one number is far from all others. It sees only the lowest and the highest, takes "one by one", and needs 63 ms instead of 35, or 166 instead of 116.
- **The rule with search,** in that same case, for misses alone in a small search (2.2 ms instead of 1.5), and for one row of a plan whose 512 ends are too many for its limit (4.9 ms instead of 3.2).

**What the switch itself costs.** By GHC's own counting, the rule reads each number once. Reading 33 ends of the search with 64 draws each takes about 4,000 steps through decisions, and that is the one cost that can be seen: 0.8 to 1.1 ms on the last plan, for one row and for misses. The check of coverage looks at 276 keys for the 256 keys of the second plan, and isn't made at all on the last two plans. The number of rows is worked out once more than without the rule. Elsewhere the difference is smaller than the spread of the times, which is about 5 to 10%.

Starting and stopping alone take 0.43 ms. No run was stopped or skipped. Ranges, allocation and live memory are in [`times.txt`](../../agda/ca30t/times.txt), the counts in [`recorded.txt`](../../agda/ca30t/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca30t/raw.csv).

## 6. Limits

- **The limits are fitted, not derived.** Another machine or another kind of plan may need others. A wrong limit costs time, never an answer.
- **The size of a search isn't its cost.** With few ends and very many numbers, or many ends that all fail, the limit of 32 can be wrong in either direction.
- **The check of coverage may refuse a request that does cover the plan,** for example if the key that is missing stands on a side that an earlier decision excludes. Then the rule uses the blocks.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca30t/run.py record'`, then `measure 7 agda/ca30t/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca30t/run.py` | Passed |
| `agda/caf2/run.sh roots $(cat agda/ca30t/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 8171999636a5b5fc09b40614c4ffded8a405bb35` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** counts, times and memory. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Without a switch, use CA30H's batch for every list of numbers.** Its worst loss in time was in the smallest plan.
2. **If a switch is wanted, choose between the search and the batch,** by the number of ends. That is where the large factors are, up to 4 or 5 for a few rows of a wide request.
3. **Don't add the choice by distance,** unless memory matters. It gains little, and one number far away turns it into a loss.

No decision of Tim's is needed for this step to land.
