# Report: step REP152 (three long absent lists)

29 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-LEAN-AFTER-1314.md` (PR 1379) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e`, with steps REP147 and REP150 · Lean 4.36.0 · Modules `Cleap/Bridge/REP152Alone.lean`, `Cleap/Bridge/REP152Faces.lean`, `Cleap/Tests/REP152Tables.lean`, `Cleap/Tests/REP152Seven.lean` · Trace [REP152](../trace/REP152.md)

## 1. Answer

The slice with 17 fields together is excluded, without going through its patterns.

* **Three absent lists have 16 fields or less together** (`total`). Step REP147 gave 17.
* **More generally** (`exactly_one`): take three absent lists of four fields or more, for seven fields. If no field is lacking in two of them, each field is lacking in exactly one, so the lists have 14 fields together.
* **11 of the 23 triples of lengths of step REP141 are left** (`sizes`), together with steps REP147 and REP150: (5, 5, 3), (4, 4, 4), (5, 4, 4), (6, 4, 4), (7, 4, 4), (5, 5, 4), (6, 5, 4), (7, 5, 4), (6, 6, 4), (5, 5, 5), (6, 5, 5).

Steps REP147 and REP150 together leave 14; this step takes out (6, 6, 5), (7, 5, 5) and (7, 6, 4). No bound changes: seven fields need 6,399 to 6,427 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The argument

1. The fields are named along the pairs of the table (step REP118). Then every face, the table without one field, is named along its pairs too.
2. A face without a field that all three lists have lacks no list. A face without a field that two have lacks one list, of four fields or more. By steps REP94, REP121, REP127 and REP128 there are six tables of the first kind, and 38 possible lists for the second, of 1,800.
3. This step finds the tables for these lists too: 81. So a face is **one of 87 tables, word by word** (`tight_of`, `one_of`).
4. Two faces are the same table once both fields are left out. The kernel tries all ways to put seven of the 87 tables together so that this is true (`joined`). It never gets a face that lacks no list. Coverage is a theorem (`mem_joins`, `fit`).
5. So no field is in all three lists. By step REP147, 17 fields need three such fields.

## 3. The counts

| For 17 fields together | Number |
| --- | --- |
| patterns: three fields in all lists, each other one in two | 2,835 |
| triples of lists with these patterns | 213,264,576,000 |
| choices of one of 87 tables for each of seven faces | 87⁷, about 3.8 · 10¹³ |
| partial choices that the join looks at | 234 |

The first three are by arithmetic and aren't theorems, nor is the last. The proof doesn't use them.

The certificates for the 81 tables have 316,643 steps, for 26 lists with 55 tables. The rest are these read backwards.

## 4. Controls

* **All tables are real** (`real`): each of the 6 and 55 serves all words, but for its list. So the classification has no table too many.
* **Seven faces are needed** (`with_six`): if the join leaves out the face `3`, a face that lacks no list is possible.
* **Five fields are too few** (`five`): there is a table that lacks three lists, no field is lacking in two of them, and four are lacking in none.
* **A lost table is noticed** (`lost_table`): the certificate for `3, 2, 5, 0, 1` is refused without its only table.

## 5. What is left

The first unmet obligation is a face that lacks two long lists. For these there is no classification for six fields. By `exactly_one`, each of the 11 triples has such a face, except (6, 4, 4) and (5, 5, 4), where each field can be lacking in exactly one list.

By computer, and not proved: no table for seven fields lacks three lists of four fields or more. Then only (5, 5, 3), which is step REP151's, and the kind with an empty list would be left before 6,400.

## 6. Checks and reproduction

With success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP152Seven                    # about 20 minutes, 5 GB; one module after the other

rustc -O -o /tmp/search150 scripts/rep150/search.rs   # only to find the certificates again
/tmp/search150 WIDTH SCALE DIRECTORY TAG < lines.txt  # one list on each line, such as 3210
python3 scripts/rep152/write.py DIRECTORY
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
