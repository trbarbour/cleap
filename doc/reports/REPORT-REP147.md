# Report: step REP147 (three missing size patterns)

29 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-LEAN-AFTER-1314.md` (PR 1379) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` · Lean 4.36.0 · Test module `Cleap/Tests/REP147Four.lean` · Trace [REP147](../trace/REP147.md)

## 1. Answer

The review's argument is right, and it is now proved. Take a clean table for seven fields whose surplus are three absent lists (`Absent₃`, step REP141).

* **Four common fields: all three lists lack one and the same other field** (`four_out`). So they have 16 fields or less together (`four_total`).
* **In any case they have 17 fields or less together** (`total`; step REP141 had 18).
* **20 of the 23 triples of lengths are left** (`sizes`). (7, 7, 4), (7, 6, 5) and (6, 6, 6) are out.
* **If they have 17, exactly three fields are in all of them, and each of the four others is in exactly two** (`seventeen`). This concerns (7, 6, 4), (7, 5, 5) and (6, 6, 5) and is where step REP152 starts.

No bound changes: seven fields need 6,399 to 6,427 orders. Nothing here says whether a table with 1,960 tails exists. By step REP138B its three lists do exist, but they can also be an empty one and two absent ones, which this step doesn't treat.

**Axioms.** `propext` and `Quot.sound` at most, pinned. No new weights and no new certificate.

## 2. The argument

1. Four fields that are in all three lists give four tight faces. By step REP94 the table then has one of two templates, `early` or `late`, up to the names of the fields. The four missing fields are `1` to `4` or `2` to `5`.
2. Step REP112 has weights for the tails without the field `5` (for `late`: without `1`). They show that the demands over the six other fields can't be met with at most two extra lists.
3. REP112 bounds the number of **all** extra lists. The proof only needs the number of those **over the six fields** (`pruned`). So if one of three lists has the field `5`, at most two are left, which is impossible. Hence no list has it (`left_out`).
4. Each field is lacking in 0, 1, 2 or 3 lists, and the three lengths and these numbers add up to 21. With four common fields and one that all lack, two fields remain. Neither is in all lists, by step REP141's `few`. So the lengths add up to 21 - 3 - 1 - 1 = 16 or less. With three common fields or fewer, four or more fields lack a list, so it is 17 or less.

`left_out` is for any surplus of at most three lists. They may be equal, and they may be in the table. With at most two lists there is no such table, which is step REP112.

## 3. Controls

* **Equal lists count as often as they are there** (`restrictions`): of three equal lists without the field `5` the restriction leaves three, so `pruned` says nothing. If one of them has `5`, two are left.
* **A wrong restriction** (`restrictions`): without the field `1` no list of the first template is left. But the check of the weights fails there, so nothing follows.
* **Fewer fields** (`five_four`): a table with 68 tails for five fields. The lists `0 2 4 1 3`, `2 3 0 1` and `1 3 4 2 0` have four common fields, and the fifth is in two of them. So the number of fields matters.
* **Observed, not proved:** for six fields a SAT solver found no such table in 1,716 random triples.

## 4. What is left

The 20 triples of lengths, and the case with an empty list. With four common fields, step REP148 looks at the lists themselves. With three, step REP152 does.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP147Four         # under 20 seconds, after steps REP112 and REP141
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
