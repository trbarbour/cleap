# Report: step REP130 (weights for a known pair of extra lists)

28 December 2026 · Claude for Timothy Barbour · Brief REP130 in `doc/TASK-LEAN-AFTER-1201.md` (PR 1258) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` (`main` with #1257) · Lean 4.36.0 · New module `Cleap/Bridge/REP130Fixed.lean` · Tests `Cleap/Tests/REP130{Data,Middle}.lean` · Script `scripts/rep130/weights.py` · Trace [REP130](../trace/REP130.md)

## 1. Answer

**Knowing the two lists is enough for the five middle patterns.** Step REP120 left 47 patterns, since its weights only know that there are two lists. Five of them have the common fields 2, 3 and 4. Step REP121 leaves 37 pairs of lists with these common fields, up to exchange and mirror image. **All 5 × 37 = 185 combinations are excluded in the kernel** (`no_table`), with eight sets of weights and in under a minute.

**This is a second proof for 37 of the 310 pairs.** Steps REP126, REP131 and REP131B (PRs 1273, 1279 and 1284) exclude them by words that the parts of a table give each other. Here there is one sum. The two proofs share the six-field tables of step REP74, but no certificate and no check.

**The premise is visible.** `Left p q` says that both lists are among 38 printed ones when a field that only the other one has is dropped. A solver says that a table for six fields can't lack another single list. For the 14 lists of five fields and the 21 of six this is what steps REP127 and REP128 are to prove. The bounds stay at 6,398 and 6,433 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The rule

Give each demand a weight, and let a tail weigh what it serves. The demands and the two lists `p` and `q` together weigh as much as the table. So if no unknown tail weighs more than 0, the known tails weigh at least as much as the demands, `p` and `q` (`Surplus.fixed`). Weights that break this exclude the pattern with this pair.

Step REP112's rule asked how light an unknown list can be, and allowed for two of the lightest. Here `p` and `q` have their exact weight, and no lower bound is needed.

`p` and `q` aren't in the table, so they may weigh more than 0 themselves. Only one combination needs this: the lists `4321` and `5432` in the first pattern (`present`).

## 3. Compared with the old bound

The least surplus in fractions, by the solver. The old rule excludes two lists over 2. The new one needs any surplus beyond the pair.

| Pattern: missing field and face | Old: least surplus | New: least surplus beyond the pair, over 37 pairs | Sets of weights |
| --- | ---: | ---: | ---: |
| (2,0) (3,0) (4,0) | 1.0000 | 0.2857 to 1.3444 | 3 |
| (2,0) (3,0) (4,4) | 1.8119 | 1.7607 to 4.1101 | 1 |
| (2,1) (3,1) (4,1) | 1.6504 | 0.3892 to 4.7083 | 2 |
| (2,2) (3,2) (4,2) | 1.6504 | 1.4231 to 4.0546 | 1 |
| (2,4) (3,0) (4,0) | 1.8119 | 1.9263 to 4.3925 | 1 |

So the old rule excludes none of the 185 combinations, and the new one all. One set often does for all pairs at once: the program then looks for the best mixture of the pairs.

## 4. Proved, and only predicted

| | Combinations | By |
| --- | ---: | --- |
| excluded in the kernel | 185 of 185 for the five middle patterns | `certs_ok`, `cover`, `no_set` |
| excluded by the solver only | 797 of 831 for the other patterns | `weights.py --others` |
| not excluded | 34 of 831 | `weights.py --others` |

There are 24 patterns up to mirror image, three of them middle ones. The other 21 have 831 combinations with the pairs that step REP121 leaves. Nothing about them is proved here.

* For 16 of the 21 patterns the program finds one set of weights for all pairs at once.
* For the other five, all with the common fields 0, 1 and 2, it excludes each pair alone, apart from 34 combinations. The faces are (0,b) (1,b) (2,b), with 1, 12, 10, 10 and 1 such pairs for b = 1 to 5.
* The pair `3210` and `4210` is among them for each of the five. There the program finds fractions of tails that serve all demands with exactly this surplus, up to its rounding. So these weights can't exclude it. I didn't turn the fractions into exact ones. Steps REP126, REP131 and REP131B exclude these pairs in the kernel.

## 5. Cost

| | |
| --- | ---: |
| weights in the eight sets | 783, 94, 1,125, 8,742, 509, 769, 1,215, 22 |
| certificates as text | 83 kB, of which 14 kB only mark the 13,699 demands |
| `REP130Data`: the tables are right, and no unknown tail is too heavy | 21 s, 0.9 GB |
| `REP130Middle`: the pairs, the known tails, the controls | 22 s, 3.0 GB |
| all weights again, with the solver | 5 minutes |

Two thirds of the certificates are for one combination, the lists `4320` and `4321` in the third pattern. It needs the demands with six letters.

For comparison, steps REP126, REP131 and REP131B need 44,560 numbers and some minutes for all 310 pairs, also those with fewer common fields, which no weights here reach.

## 6. Controls

* `wrong_set`: sets of weights fail with pairs of other sets.
* `light_pair`: with the lists `0234` and `6423` no set excludes anything.
* `present`: without the condition that the lists are absent the last set isn't allowed.
* `sizes`: 37 pairs, and 185 combinations.
* `weights.py` checks all eight sets again with whole numbers, without Lean, and makes the 37 pairs from the printed lists.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP130Middle              # a minute, after step REP120
python3 scripts/rep130/weights.py                # 10 seconds, without Lean or a solver
python3 scripts/rep130/weights.py --make         # the weights again; needs scipy
python3 scripts/rep130/weights.py --values       # the table in section 3; 40 minutes
python3 scripts/rep130/weights.py --others       # the predictions in section 4; an hour
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
