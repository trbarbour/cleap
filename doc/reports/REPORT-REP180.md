# Report: step REP180 (which fields the four words have)

30 December 2026 · Claude for Timothy Barbour · Brief REP180 of the work packages after #1508 (`TASK-LEAN-AFTER-1508.md`, #1570) · Base: `001d878051e87f7514eb0b44309bd2989dde4260` (`main` with #1569) · Lean 4.36.0 · Module `Cleap/Bridge/REP180Masks.lean` · Tests `Cleap/Tests/REP180Seven.lean` · Trace [REP180](../trace/REP180.md)

## 1. Answer

**The first part of the mask note holds, and it needs none of the note's cases.** Take any four words for each of seven or more fields, so that any two views agree on what they share (`Parts 4`). Then:

| Result | Lean |
| --- | --- |
| Four sets of fields, the **masks**, give the fields of the words in every view. | `masks` |
| Each question has an answer in each of the four slots, right in every view that sees it: its **marks**. | `marks` |
| Masks and marks are unique. | `masks_unique`, `marks_unique` |
| At most three fields tell the masks apart, and at most two if a mask is repeated. | `Masks.anchors` |

No premise says that two presences differ, that a field varies or that the family is broken. Masks may be equal, from the start or after a field is left out. The bounds for seven fields don't move: they stay at 6,400 to 6,427.

**Axioms:** `propext` and `Quot.sound` at most.

## 2. What the other steps can use

`mask`, `Masks` and `Marks` are the wording that the owners of steps REP181, REP182 and REP183 agreed on. Each copies it.

* How often a full mask `d` says yes to a question is `times rs d`. A view that keeps `d` apart from the other masks shows this number (`Marks.count_apart`). A view where `d` and `e` become equal shows the sum (`Marks.count_two`). `Marks.count` is the general form.
* `Masks.mem_iff`: a field varies among the masks exactly if it varies in the views that have it.
* `of_table`: all this for the spare words of a table with 1,961 tails, from step REP169's `Left`.

## 3. The argument

**The key.** Look for two fields that fill all four cells of some view: both there, only the first, only the second, neither. If there are any, take them. They tell all four words apart in every view that has both. If there are none, take the fields that tell the words of one view apart, and add the field that this view lacks if they are fewer than three. This gives at most three fields (`key`).

**The slots.** Take a view that sees the key and the question. Each of its words gives a slot: the key of the word, looked up in other views, says which fields the slot has (`look_eq`), and the word says the answer.

**Why every other view agrees.** Four rows are determined by their columns taken three at a time (step REP171's `few_rows`, and step REP170). So it is enough to compare three columns.

* Three fields need six fields with the key. Some view sees them all.
* The question and one field: again six at most.
* The question and two fields: six if the key has two fields, and seven if it has three. No view sees seven. But then **no two fields fill all four cells**. So these two miss a cell, and the counts of the pairs decide the count of all three (`corner`).

This replaces the note's exchange of old and new anchors, and also the check of 2,214 cases in the digest of #1570. It uses that a key of three fields is taken only if no pair would do.

## 4. Controls

| Control | Lean |
| --- | --- |
| `five` of step REP171, which no four words give: masks of sizes 6, 6, 6 and 7, all different | `five_masks` |
| Both exchanges of `five` have marks, each in the slot with all fields. Together they have none: without `0` no word has both. | `five_marks`, `five_joint` |
| `lone` of step REP171: the full mask twice, the one without `0`, the empty one | `lone_masks` |
| Four words with the same fields | `constant` |
| Two masks that become equal in a view, with the sum of their counts | `collision` |
| **Four fields aren't enough**: views that agree and have no masks | `star` |
| Three fields can be needed to tell four masks apart | `three_needed` |
| Other masks and other marks are refused | `wrong_masks`, `wrong_marks` |

## 5. The first thing that is not met

**Two questions together.** `five_joint` shows that marks for a pair of questions need not exist, so there can be no such theorem for views alone. With seven fields and a key of two, two questions and one more field already need seven. Steps REP181 and REP182 treat what remains, by cases on how many masks are equal.

Seven fields are assumed. By hand, masks alone need only six, since a key of three then needs only pairs. Five fields are open. By a program for up to four fields, 88 of 417 families fail with three fields and 264 of 4,140 with four. This program isn't part of the step.

## 6. Proposals

Each is something to weigh, not a decision.

* Use `masks` and `marks` as they are in the join. They hold for any table, so the join doesn't have to prove a premise for them.
* No change to a procedure, command or default is proposed.

## 7. Checks and reproduction

All with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP180Seven             a few seconds after step REP169's tests
```

**Shared files changed:** none. The modules are registered as examples by files of their own. No declaration is generated, so there are no pins. No production, CI, command or policy change.
