# Report: step REP137 (the odd one of three words)

28 December 2026 · Claude for Timothy Barbour · Brief REP137 in `doc/TASK-LEAN-AFTER-1258.md` (PR 1314) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` (`main` with #1312) · Lean 4.36.0 · New module `Cleap/Bridge/REP137Minority.lean` · Tests `Cleap/Tests/REP137Classes.lean` · Trace [REP137](../trace/REP137.md)

## 1. Answer

**The review's step 1 and the first half of step 2 are proved**, for any fields with any names.

* **The setting** (`Parts₃`): for each field `m` three words without `m`, as a multiset. Any two triples agree on what they share, each word as often. A table with three tails too many gives such triples (`of_spare`).
* **The odd word is well defined** (`meets_iff`): whether two questions have the same odd word is the same for every field `m` that they aren't about. This needs no number of fields.
* **It is an equivalence relation** on the questions that vary (`linked_equiv`), with seven fields or more. Three questions are about six fields at most, so one deletion shows all three.
* **Four classes use all fields** (`four_cover`): any four questions from different classes are about all fields together. This holds for every choice of the four.
* **Otherwise three slots are enough** (`slots_of`), and the slots are computed.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The definitions

A question is a pair of fields. `says (x, x)` asks whether a word has `x`, and `says (x, y)` whether it has `x` before `y`. If one of them is absent, the answer is no.

Two of three words always agree. `most` is their answer, and a word is `odd` if it answers otherwise. At most one occurrence is odd (`odd_count`). So if two of the words are equal, they are never odd, and no numbering of the words is needed.

Two questions are `Linked` if some field shows both and one word is odd for both. A question `Varies` if it is linked to itself.

## 3. How this fits the other steps

| Step | Takes | Gives |
| --- | --- | --- |
| REP137 | `Parts₃` | `Four` implies the cover condition; without `Four`, `Slots` |
| REP139 | a table, and the cover condition as a premise | there is no `Four` |
| REP138 | `Slots` | three words with these parts |

`Four` says that four questions vary and no two are linked. So it covers five or more classes too. The three steps don't import each other. A later step joins them.

## 4. Examples and controls

* **The review's example** (`swaps`): four exchanges of neighbours. The triples agree on all 21 overlaps, there are four classes, and no choice of three slots works.
* **Two equal words** (`twice`): 30 questions vary, all in one class.
* **An absent field** (`absent`): the first word lacks the field 0. The question for 0 and its comparison with 1 have this word as the odd one. A comparison of 2 with 3 has another one.
* **Six fields are too few** (`six_agree`, `six_not`): the triples agree, and the relation isn't transitive.
* `spoilt_not`: with one word changed the triples don't agree.

## 5. What is left

Nothing for this brief. That actual tables don't have four classes is step REP139, and the three words are step REP138.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP137Classes         # seconds
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
