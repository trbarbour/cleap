# Report: step REP138 (three words from their parts)

28 December 2026 · Claude for Timothy Barbour · Brief REP138 in `doc/TASK-LEAN-AFTER-1258.md` (PR 1314) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` (`main` with #1312) · Lean 4.36.0 · New module `Cleap/Bridge/REP138Slots.lean` · Tests `Cleap/Tests/REP138Three.lean` · Trace [REP138](../trace/REP138.md)

## 1. Answer

**An assignment of three slots is all that is missing, and it is also necessary** (`glued_iff`). For four or more fields with any names:

> Triples come from three words exactly if they agree on what they share and there is an assignment.

* **The setting** (`Parts₃`): for each field `m` three words without `m`, as a multiset. Any two triples agree on what they share.
* **The assignment** (`Assigned`) gives each question one of three slots. If two questions vary without the field `m`, they have the same slot exactly if one word is odd for both. Nothing is asked of other questions.
* **The words are computed** (`glue₃`) and have no repetitions (`glue₃_nodup`). Without `m` they are the triple of `m`, each word as often (`glue₃_fits`).

The brief asks for seven fields. Four are enough here, because the assignment is given. For three the theorem is false (`three_not`). Seven are needed to find the assignment, which is step REP137.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The proof

1. **What a slot wants** (`want`): the answer of most words, except for the questions that vary and have this slot. There it is the other answer. This doesn't depend on the missing field (`want_same`).
2. **The words of a triple have slots** (`placed`). A word that is odd for some question gets the slot of that question. Two words can't get the same slot. Words that are never odd take the slots that are left (`fill`), however many there are. They are equal, so the order doesn't matter.
3. **Answers determine a word** (`eq_of_says`): which fields it has, and which of two comes first. So each slot has one word in each triple (`part`), and the three are the triple, repetitions included (`part_perm`).
4. **The words of one slot agree** (`part_parts`). So step REP71 glues them. Its proof that the order is transitive looks at three fields with a fourth one missing.

**The converse** (`Glued₃.assigned`): the slot of a question is the place of its odd word.

## 3. Examples and controls

| Theorem | What it shows |
| --- | --- |
| `none_varies`, `one_class` | three or two equal words are found again, each as often |
| `two_classes`, `three_classes` | a slot that no question has; an empty word |
| `other_order` | other names of the slots give the words in another order |
| `nowhere` | the field 3 is in no word |
| `wrong_slots` | one slot for two classes is no assignment, and what `glue₃` makes of it has other parts |
| `swaps_none` | the review's example agrees, but has no assignment, so no three words |
| `three_not` | three fields: 1 before 2, 2 before 0, 0 before 1. All agree, and no word has these parts |

## 4. How this fits the other steps

Step REP137 gives an assignment for seven fields, unless there are four classes. Step REP139 is to exclude four classes for tables. This step doesn't import them. `Slots` of REP137 implies `Assigned`, since both say the same with one missing field and with some missing field.

## 5. What is left

Nothing for this brief. The three steps are still to be joined into one theorem about tables.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP138Three         # seconds
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
