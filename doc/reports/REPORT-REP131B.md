# Report: step REP131B (no two extra lists, if the lists for one part are complete)

28 December 2026 · Claude for Timothy Barbour · Follow-up of brief REP131 in `doc/TASK-LEAN-AFTER-1201.md` (PR 1258), agreed with the coordinator · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` (`main` with #1257), with steps REP126 (PR 1273) and REP131 (PR 1279) · Lean 4.36.0 · Tests `Cleap/Tests/REP131B{Data,One,Two,Pairs}.lean` · Script input `scripts/rep131b/claims.txt` · Trace [REP131B](../trace/REP131B.md)

## 1. Answer

**The last 124 of step REP121's 310 pairs are excluded in the kernel** (`no_pair`). They have five fields in one list, and four or five in the other. With steps REP126 and REP131 this makes all 310.

**So seven fields have no 1,959 tails that are enough, on two conditions** (`no_final`). Step REP121 prints 14 lists of five fields and 21 of six, and a solver says that a table for six fields can't lack any other single list of these lengths. In Lean the two conditions are premises:

* `Five`: a table for six fields that lacks one list of five fields lacks one of the 14.
* `Six`: the same for six fields and the 21 lists.

Steps REP127 and REP128 are to prove them, in this form. Step REP129 then joins the results. The lower bound would become 6,399 orders. **Until then the bounds stay at 6,398 and 6,433.**

Nothing else is assumed. Step REP119's condition isn't needed, and there is no search over seven fields.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The reduction

A table for seven fields with 1,959 tails has two extra lists in one of seven sizes (step REP117). Step REP126 excludes three without a premise, and step REP131 one with `Six`. The others are 5 and 4 fields with two or three common, and 5 and 5 with three.

The part without a field that only one list has lacks only the other list. So by `Five` and step REP121 that list has one of the known forms there. `inputs` has all pairs that pass: 336 with exchange and mirror image, 124 without.

## 3. The refutation

**A part is impossible with some words that other parts give it.** That is the way of step REP131, with one step for each word. Here the ways aren't written down. A claim says which words it needs, and `known` looks for a part that has them or can't have them. So the claims are the only data.

| Claims | Pairs with exchange and mirror image |
| --- | ---: |
| `01234` isn't there, `10352` isn't there (step REP126) | 208 at most |
| six lists of five fields at once: impossible with eight words | 62 |
| four lists at once, and three lists at once | 30 and 22 |
| a part that lacks nothing, two claims | 90 at most |
| one list, seven claims | 2 to 22 each |

These numbers count a pair for every claim that refutes it. None of the fourteen claims can be left out (`each_needed`).

**Cost.** 17 claims with 11,455 numbers in six theorems, in two modules that build at the same time. They take 57 s and 5.1 GB at most. `REP131BPairs` takes 105 s and 8.1 GB, mostly for `each_needed` and the other tests of all pairs. The certificates have 36 kB as text.

| Step | Pairs | Numbers |
| --- | ---: | ---: |
| REP126 | 18 | 27,016 |
| REP131 | 168 | 6,089 |
| REP131B | 124 | 11,455 |
| All | 310 | 44,560 |

## 4. Controls

* `counts`: 336 pairs.
* `each_needed`: for each of the fourteen claims a pair that is left without it.
* `words_needed`: without the words of other parts no pair is refuted.
* `lost`: a certificate without its last step is refused.

## 5. What is left

`Five` and `Six`. The thread for steps REP127 to REP129 has agreed on both statements, and writes the theorem for 6,399 orders from `no_final`.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP131BPairs                                         # three minutes, after step REP131
rustc --edition 2021 -O -o /tmp/certificate126 scripts/rep126/certificate.rs
/tmp/certificate126 scripts/rep131b/claims.txt 3 > /tmp/claims.lean         # the claims and certificates again
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
