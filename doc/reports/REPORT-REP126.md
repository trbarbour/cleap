# Report: step REP126 (two extra lists of four fields)

28 December 2026 · Claude for Timothy Barbour · Brief REP126 in `doc/TASK-LEAN-AFTER-1201.md` (PR 1258) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` (`main` with #1257) · Lean 4.36.0 · New modules `Cleap/Bridge/REP126{Quiet,Parts}.lean` · Tests `Cleap/Tests/REP126{Data,One,Two,Three,Four}.lean` · Scripts `scripts/rep126/{claims.txt,certificate.rs}` · Trace [REP126](../trace/REP126.md)

## 1. Answer

**With seven fields, the two extra lists of 1,959 tails can't both have four fields** (`no_four`). No premise is left. Step REP117 leaves seven sizes for the two lists. Three of them have four fields in both lists, with one, two or three common fields. All three are now impossible, so four sizes are left (`sizes_left`): 5 and 4 fields with two or three common, 5 and 5 with three, 6 and 4 with three.

The brief asked for the two single pairs first, and for the nine with three common fields if possible. All are excluded. So are seven more pairs that only step REP119's condition ruled out before. That condition isn't used here.

**There is no search over seven fields.** A table for seven fields has a part without each field, and each part is a table for six. Two parts share the tails that have neither missing field. For each pair of lists one tail must be in one part and can't be in the other, or something close to that. This took 13 claims about six fields and 27,000 steps in the kernel, four to five minutes of processor time.

The bounds stay at 6,398 and 6,433 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The reduction

* **Ranks** (`named_of`). The fields get their places in the order of the pairs as names. This is step REP121's transport, now for any number of fields and extra lists.
* **Exchange and mirror image** (`Lacks.swap`, `Named.mirror`). The tails read backwards, with the places counted from the other end, are a table again.
* **Parts** (`Named.part`). Without the field `z`, the other names close the gap. The lists with `z` are no longer extra.
* **None is forgotten** (`covered`). Without a field that only `p` has, `q` is the only extra list, so by step REP121 it is `3210`, `4321` or `5432` in that part, and the other way round. The kernel goes through all lists of four fields. What is left is 1, 1 and 16 pairs up to exchange and mirror image. With step REP119's condition the 16 would be 9, as the review says.

## 3. A cheaper search

If an absent list serves a demand, the demand has two tails instead of one. Step REP121 chose these two tails for all six such demands, in all ways. For two lists that gives 10,000 to 130,000 starts.

**Here these demands are quiet**: they are left out of the state, and nothing has to serve them (`Quiet.walk`). The choice is made for one of them, or for none. That gives 1 to 9 starts. What is left out can only make a refutation harder to find, never wrong (`walk_sound`). A start computes its own quiet demands, so no list of them has to be trusted.

| Lists absent from six fields | All demands chosen (step REP110) | One or two chosen | With the claims before |
| --- | ---: | ---: | ---: |
| `3210`, `4321` | 15,912 starts, 48,785 steps | 9 starts, 2,750 steps | 3 starts, 1,880 steps |
| `4210`, `4321` | 15,120 starts, 42,089 steps | 3 starts, 3,700 steps | 3 starts, 997 steps |
| `4310`, `4321` | 10,836 starts, 29,427 steps | 3 starts, 2,737 steps | 3 starts, 788 steps |

If all demands of the absent lists are quiet, one certificate is about every table that lacks some of them or none (`Quiet.shared`). A step takes the kernel about 6 ms, and a theorem about 4 seconds more for its tables.

## 4. The claims

A *claim* has absent lists, words that are known to be in the table, and words that aren't. It holds if there is no such table. So a claim with one known word says that no table has it. A claim can use those before it, in the same or the mirrored form. That saves about half of the steps.

| Absent | Claim | Steps |
| --- | --- | ---: |
| `4321` or none | `01245` is there | 11,724 |
| none | `01342` is there | 2,355 |
| `4321` | `10452` is there | 1,803 |
| `4321` | `10352` is there | 483 |
| none | `10352` isn't there | 265 |
| none | `01234` isn't there | 5 |
| `3210` or none | `45210` isn't there | 2,766 |
| none | `34210` or `54312` is there | 321 |
| five pairs of lists | two or three words aren't there together | 7,119 |

**Example.** Let `p` be `3210` and `q` be `4310`. In the part without the place 0 neither list is extra, and the tail `12456` must be there: it is `01345`, the mirror image of `01245`. The part without the place 3 has no extra list either. There the same tail would be `12345`, the mirror image of `01234`, and that isn't there. So there is no table.

**The pair `3210`, `6543`** is the only one with one common field. In the part without 3 no list is extra. The tail `45210` isn't in the part without 6, which lacks `3210`, and `65412` isn't in the part without 0 by the mirror image. But the part without 3 has one of the two.

A certificate of 11,724 steps would need too much memory in one theorem. So it is cut: the search ends a state that has some words together, because a claim of its own says that no table has them. With these parts there are 14 theorems of at most 2,800 numbers.

## 5. Controls

* `real`: step REP121's table for six fields that lacks `4321` has the form of the claims, and the words that they say it has (`real_words`). So the claim with this list and no words doesn't hold (`not_all`).
* `lost`: a certificate without its last step is refused. `unready`: so is a claim without the claims before it.
* `other`: a reason with another part, or without one of its two words, is refused.
* The certificates are found by a program that nothing relies on. A wrong one makes the check fail.

## 6. What this means for the other pairs

This section is **evidence from a solver and no theorem**. The other 292 of step REP121's 310 pairs have a list of five or six fields. They rest on the lists of 14 and 21 that steps REP127 and REP128 are to prove complete. If these are taken as given, the same kind of argument excludes all 292. Step REP131 takes this up.

The same change should help steps REP127 and REP128. In samples of 45 lists each, one demand with a choice was always enough to refute a list of five or six fields. A list then needs at most ten starts.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP126Four                                            # two minutes on four cores, after step REP121
rustc --edition 2021 -O -o /tmp/certificate126 scripts/rep126/certificate.rs
/tmp/certificate126 scripts/rep126/claims.txt 5 > /tmp/claims.lean           # the claims and certificates again
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
