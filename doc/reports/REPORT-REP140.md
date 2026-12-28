# Report: step REP140 (1,960 tails for seven fields)

28 December 2026 · Claude for Timothy Barbour · Brief REP140 in `doc/TASK-LEAN-AFTER-1258.md` (PR 1314) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` (`main` with #1312) · Lean 4.36.0 · Module `Cleap/Bridge/REP140Three.lean` · Test `Cleap/Tests/REP140Seven.lean` · Script `scripts/rep140/tables.py` · Trace [REP140](../trace/REP140.md)

## 1. Answer

Take any 1,960 tails that are enough for seven fields. Drop unknown and repeated fields from each. Without a premise (`spares`):

* The tails are all different, and **none can be left out**. Step REP129 excludes 1,959 tails.
* Each field has three spare lists, and these fit together.

**If three lists give all these spare lists** (`Glues`, the premise), then up to their order they are of one of two kinds (`left`, `Kind`):

| | The first two | The third |
| --- | --- | --- |
| `all` | absent, three fields or more | absent, three fields or more |
| `one` | absent, two fields or more | the empty tail, which is there once |

At most four fields are in all three lists. Two lists may be the same. The empty one can't be there twice.

**For 6,400 orders** two things are left to prove (`next_bound`): that three lists always give the spare lists, and that no table for the fields `0` to `6` is a `Kind`. This step claims neither. The bounds stay at 6,399 and 6,433.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The proof

* `least`: 1,960 tails are the least, by steps REP89 and REP129. So a table with 1,960 can't lose one. A tail that is there twice could go.
* `Firm.present`: if an extra list is a tail, the table without it still has all required lists. So it can be left out, unless it is the empty tail, which the condition asks for by itself.
* `Firm.one_empty`: without a field `m` only two different tails are empty, `[]` and `[m]`. So the empty list is extra once at most, and then no list with one field is.
* The lengths are those of step REP93 for absent lists.
* `tight` in `kinds`: a field of all three lists gives a tight face, and step REP94 allows four.

Everything but `Kind` is for any number of extra lists and any number of fields from two.

## 3. Examples and controls

All are for four fields, where 16 tails are the least, and checked in the kernel. None of their tails can be left out.

* `apart`: three absent lists, with three, four and three fields.
* `one`: the empty tail, and absent lists with two and three fields. So two fields are possible beside the empty one.
* `same`: one absent list twice, and the empty tail.
* `loose`: three more copies of the empty tail. The counts are right, but tails can be left out, and this is no `Kind`.
* `more_there`: three extra tails that are there can be left out.
* `wrong_list`: with one list turned round the counts fail.

## 4. What is left

* **The premise.** Steps REP137 and REP138 are to build three lists from the spare lists if there are at most three classes of questions. Step REP139 shows that actual tails have no more. Their join gives `Glues`.
* **The tables.** Absent lists with four fields or more were the rule for two extra lists. Here three fields, or two beside the empty one, aren't excluded yet. Step REP141 looks at six-field parts.

## 5. Checks and reproduction

Here, on the base above, with success: `lake build --wfail Cleap.Tests.REP140Seven` and the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build, `lake test`, `lake exe coverage`, `lake exe inventory` and the self-tests are left to CI.

```text
lake build Cleap.Tests.REP140Seven      # seconds, with step REP129 built
python3 scripts/rep140/tables.py        # finds the three tables, with python-sat
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
