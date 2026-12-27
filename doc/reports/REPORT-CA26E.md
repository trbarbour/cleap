# Report: step CA26E (avoid pairwise repetition constraints)

26 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA26.md` (PR 975), CA26E · Trace [`doc/trace/CA26E.md`](../trace/CA26E.md) · Base `aa683e36` · Sources [`agda/clients/CA26E/`](../../agda/clients/CA26E), [`agda/test/refused/CA26E/`](../../agda/test/refused/CA26E), [`agda/ca26e/`](../../agda/ca26e)

## 1. Answer

**One link for each later place of a key is enough.** The solver gives the same rows in the same order as with CA19B's equalities between all pairs of places. This is proved for all keys, decisions and guards.

**Each position gets at most one condition:** the bit that was decided for its key, or a link to the first place of the key. A first place of an open key gets none. So

> conditions + price = positions,

where the price is the number of open keys that the block draws.

**For n places of one open key** that is n − 1 conditions instead of n(n − 1)/2: 47 instead of 1,128 for 48 places. **Where all keys differ** there is nothing to save, and both compare each pair of keys. In no case are more keys compared than before.

## 2. How it works

The scan goes through the positions once and keeps a list of the open keys seen so far, each with its first place.

| The key of a position | Condition | Keys compared |
| --- | --- | --- |
| Decided earlier | Its bit, as in CA19B | None |
| Open, in the list | A link to its first place | Those in front of it in the list, and itself |
| Open, not in the list | None; it is added in front | All in the list |

| Module | Content |
| --- | --- |
| `Linked` | The part that runs: `linked`, `solved-by-links`, and `compared`, the number of comparisons. No proof |
| `Exact` | The theorems |
| `Controls` | Closed cases, and what goes wrong without links or presets |
| `Program` | What the compiled comparison prints. Not in the verified core |

## 3. What is proved

For all keys, decisions and guards:

| Statement | Name |
| --- | --- |
| The conditions hold of a row exactly if it agrees with the decisions and has one bit for each key | `linked-right` |
| **CA19B's conditions and these have the same models** | `same-models` |
| **The solver's list is CA19B's list,** with its order | `same-rows` |
| **Conditions plus price are the number of positions** | `conditions` |
| At most n(n − 1)/2 keys are compared, which is what CA19B always needs | `compared-≤` |

The proof reads the first place of a key as a decision that was just made. CA18D's test adds the bits of a row to the decisions in the same way, so one induction is enough, and no pair of places appears in it.

By `same-rows` everything that CA19B proves about its list holds for this one, also what the search shows at any fuel.

## 4. Controls

**Six positions,** where CA19B always compares 15 pairs:

| Keys | CA19B's conditions | Here | Keys compared here | Price |
| --- | ---: | ---: | ---: | ---: |
| x, x, x, x, x, x | 15 | **5** | 5 | 1 |
| Six different ones | 0 | 0 | **15** | 6 |
| x, y, z, x, y, z | 3 | 3 | 9 | 3 |
| x, x, y, y, z, z | 3 | 3 | 6 | 3 |
| x, y, x, y, x, y | 6 | **4** | 7 | 2 |
| x six times, decided | 21 | **6** | 0 | 0 |
| x, y, z, x, y, z; x was decided | 5 | **4** | 4 | 2 |

These are `six`, `threes` and `preset`. With two places for each open key the conditions are as many as before.

**Rows by hand** for the keys x, y, x: four without a guard, two for "the first two are equal", none for "the two places of x differ", and two if x was decided (`rows-by-hand`).

**Without any condition for repeated keys** the same block has 8 rows instead of 4. The guard "the two places of x differ" then has 4 rows, and it is a contradiction (`links-needed`). The links can be left out only where the repeated keys were all decided (`decided-anyway`).

| Wrong account | Refused file |
| --- | --- |
| No condition for repeated keys | `LinksDropped`: the second row has x false and x true |
| The links without the presets | `PresetsDropped`: 4 rows, not 2 |
| The conditions are CA19B's own | `SameConditions`: 3 for three places, not 2 |
| Finding the first places is cheap for all keys | `ComparisonsSaved`: 15, not 5 |

Each has an accepted twin. I also put six faults into copies of `Linked`: a link left out, a new key not remembered, a preset left out, a link that says "different", a link to a wrong key's place, and a wrong count of comparisons. Agda refuses the proofs for each.

## 5. Compiled

[`agda/ca26e/run.py`](../../agda/ca26e/run.py) compares the program with an account in Python that tries every row and compares all places in pairs. **5,000 requests agree** in the ordered rows, both by the links and by CA19B's conditions, and in all four numbers. The blocks have up to seven positions and one to five keys. In 1,920 a key has three places or more, 1,227 draw a decided key, and 1,865 have no row. The links are fewer than CA19B's conditions in 2,179 and never more. Leaving the links out gives other rows in 2,268, so the comparison would notice it.

**What one request enters,** by GHC's own counting, for 48 positions without a guard. The question is whether any row is left; no row is listed.

| Keys | Conditions: CA19B, here | Keys compared: CA19B, here | Steps along the store: CA19B, here |
| --- | --- | --- | --- |
| One key | 1,128, **47** | 1,128, 47 | 53,016, **1,128** |
| One key, decided | 1,176, **48** | 1,128, 0 | 56,448, **1,176** |
| 8 keys in turns | 120, 40 | 1,128, 208 | 4,380, 820 |
| 8 keys in groups of six | 120, 40 | 1,128, 68 | 3,120, 960 |
| 24 keys in turns | 24, 24 | 1,128, 576 | 300, 300 |
| All different | 0, 0 | 1,128, 1,128 | 0, 0 |

CA19B also renames each condition once for every position in front of it, 17,392 times for one key. The scan makes each condition once, in its final place.

**Times** in milliseconds for 100 equal requests in one new process, the search for first places included: median (least to most) of seven rounds after a warm-up. A process without a request takes 4.34 (3.86 to 5.39).

| Keys | CA19B's conditions | Links | Allocated: CA19B, links |
| --- | ---: | ---: | ---: |
| One key | 1,087.49 (1,058.32 to 1,101.03) | **24.98** (24.61 to 43.15) | 5,136 MB, 113 MB |
| One key, decided | 1,082.24 (1,066.35 to 1,105.22) | **23.95** (23.63 to 40.98) | 5,076 MB, 104 MB |
| 8 keys in turns | 107.33 (104.80 to 114.91) | 25.93 (24.96 to 42.36) | 536 MB, 111 MB |
| 8 keys in groups of six | 103.09 (102.04 to 110.71) | 32.15 (31.91 to 32.60) | 529 MB, 149 MB |
| 24 keys in turns | 28.87 (28.16 to 54.32) | 21.93 (21.35 to 43.59) | 83 MB, 66 MB |
| All different | 26.18 (24.93 to 26.86) | 22.83 (22.51 to 23.92) | 23 MB, 12 MB |

Reading the request is part of each time. The links have the lower median in all ten cases, also where they save no condition. The most live data that a collection saw is under 0.1 MB with links and 0.8 MB with CA19B's conditions. All rows are in `times.txt`, all rounds in `raw.csv`. Four processors, no other work of mine, a load of 0.98 before the start.

## 6. Limits

- **Where all keys differ nothing is saved,** and the list of seen keys is made for nothing.
- The scan is still quadratic in the number of different open keys. A tree over the keys would change that. It isn't tried here.
- The store may define its names in another way than with CA19B's conditions. Only the rows are proved equal, and not the stores.
- `solved-by-links` is a private input of the solver. CA19B and its users are unchanged.

**Adopted on 27 December 2026.** Tim agreed to the recommendation below. CA19B now has CA19A's conditions, and the earlier ones, with all pairs, are in `CA26E.Pairs`. "CA19B's conditions" in this report are those earlier ones.

**Recommendation:** adopt these links in place of CA19B's pairs when that code is next changed. They give the same rows, never more conditions in any request that was tried, and no case that was timed got slower. This changes a shared module's input to the solver, so it is Tim's decision, and nothing is changed here.

**CA19A already has almost these conditions.** I found that on 27 December, after this study was finished. `CA19A.Compile.added` links each later place to the first place of its key too, and `number` there is `conditions` here. It differs in one case: of a decided key it tells the bit at the first place only, and links the others to it. In a run like that of section 5 its times can't be told from those here, and the bytes allocated differ by 11% at most. So the simplest way to adopt the links is to give CA19B the conditions of CA19A, with no new definition in shared code. What this study adds is the count of comparisons, the measured difference to all pairs, and the proof that both have the same rows.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=aa683e364f5bcb4fb99c9f21cb377e7c0590e88b agda/scripts/check.sh` | Passed. The nine parts were run one or a few at a time, since the machine restarted during the first run; the parts that had passed weren't repeated. The four refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca26e/roots.txt)` | Passed. The three modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca26e/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the entries. **Measured:** the times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.
