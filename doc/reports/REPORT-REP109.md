# Report: step REP109 (what 1,959 tails for seven fields would have to be)

27 December 2026 · Claude for Timothy Barbour · Brief [REP109](../TASK-LEAN-AFTER-1033.md) · Base `b19ded70933e805712f383c5b68402905aaaf960` (#1143) · Lean 4.36.0 · Module `Cleap/Bridge/REP109Rest.lean` · Tests `Cleap/Tests/REP109Seven.lean` · Trace [REP109](../trace/REP109.md)

## 1. Answer

**The review's reduction holds, and Lean proves it without a premise.** Take any 1,959 tails that are enough for seven fields, and drop repeated and unknown fields. Then no two tails are the same, and two lists `p` and `q` account for all that is there too much. `p` isn't a tail, and one of these holds (`seven_left`):

| Case | `q` | What is known |
| --- | --- | --- |
| `one` | the empty tail | `p` has two fields or more |
| `three` | absent too | both have the same three fields |
| `long` | absent too | both have four fields or more, and at most four in common |

**Whether such tails exist is still open.** If none of the cases has a table, seven fields need 6,399 orders (`next_bound`). Today's bounds are 6,398 and 6,433.

**Axioms.** `propext` and `Quot.sound` at most, pinned for every theorem.

## 2. The steps

1. **No tail can be left out.** REP89 excludes 1,958 tails, so REP100's `seven_settled` has no premise any more (`settled`).
2. **Three fields at least.** If neither list is empty, REP93 gives both three fields or more. If one is empty, the other has at least two.
3. **One list alone** (`lone`). Let `q` have a field `x` that `p` hasn't. Keep only the tails without `x`. By REP84 that is a table for six fields with one tail too many, and its extra list is `p`. It is still absent, and the empty tail is still there. REP95 says that `p` has four fields or more.
4. **So with three fields in `p`** each field of `q` is in `p`. As `q` has at least three, the fields are the same. This is the review's implication (`three_same`).
5. **Common fields** (`common_tight`). Each gives a tight face, and by REP94 at most four faces are tight together.

`Residue` has the conditions as its fields: the condition of step REP46 with the empty tail, the size, no tail twice, no field twice, only the seven fields, and absence. So the next steps don't have to derive them again.

## 3. A finer list

With two absent lists there are 14 types (`types`). The numbers are the fields of the longer list, of the shorter one, and the common ones:

| Longer, shorter | Common |
| --- | --- |
| 3, 3 | 3 |
| 4, 4 | 1, 2, 3, 4 |
| 5, 4 | 2, 3, 4 |
| 5, 5 | 3, 4 |
| 6, 4 | 3, 4 |
| 6, 5 | 4 |
| 7, 4 | 4 |

* **Two equal lists** have three fields or four (`equal`).
* **With four common fields** (`four_common`) the tails without one of them are given by REP94's `early` or `late`, up to names.

## 4. Controls

All are tables for five fields with 67 tails, two above the least number, where no tail can be left out.

* **Three fields and four** (`mixed`): `0 1 2` and `0 1 3 4` are both absent. So the review's implication fails for five fields. `alone` does step 3 on this table, and the result is a table for four fields without `0 1 2`. For six fields REP95 excludes that.
* **Five common fields** (`all_common`): REP100's table with two equal lists. So the bound of four needs more fields too.
* **No case is void** for five fields (`each_case`): one table for each of the three.
* **Other lists** (`wrong_lists`), or a table without the empty tail, are refused.
* Absence is needed in step 3: REP95's `present_three` has a list of three fields that is a tail.

`scripts/rep109/tables.py` counts the two new tables and the 14 types without Lean.

## 5. What is left

Each of the three cases is a brief of its own: `three` is REP110, `one` is REP111, and `long` with four common fields is REP112. **`long` with one, two or three common fields is in none of them.** That is 7 of the 14 types.

I didn't search for a table with 1,959 tails, as the brief asks.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP109Seven
python3 scripts/rep109/tables.py             # a second
```

**Shared files changed:** none. The modules are registered as examples by files of their own. No declaration is generated. No production, CI, command or policy change.
