# Report: step REP139 (at most three classes of questions)

28 December 2026 · Claude for Timothy Barbour · Brief REP139 in `doc/TASK-LEAN-AFTER-1258.md` (PR 1314) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` (`main` with #1312) · Lean 4.36.0 · Module `Cleap/Bridge/REP139Present.lean` · Test `Cleap/Tests/REP139Classes.lean` · Trace [REP139](../trace/REP139.md)

## 1. Answer

**The review's argument holds.** Take tails for seven fields that meet the condition of step REP46, and their spare lists (step REP81). Ask of each word whether it has a field, or has one field before another. Where three words differ, one is odd. Questions with the same odd word are a class. Then there are **at most three classes** (`no_four`, `three_classes`).

The review's four words with one swap each fit together and have four classes (`swaps_agree`, `swaps_four`). They are no table's spare lists (`swaps_no_tails`). So actual tails exclude what the triples alone allow.

**Premise.** `Sorted`: questions with the same odd word are a class, and four questions from different classes use all fields. This is step REP137's result for three words that fit together. Its definitions are copied word for word, so the join is by unfolding.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The proof

1. **At most one field is in some words and not in others** (`one_varies`). Suppose there are two, `x` and `y`. If their questions are in different classes, two more classes add four fields, which makes six. If they are in one class, three others use all fields but `x`, and also all but `y`. So they use all seven, but they have six at most.
2. **No field is absent everywhere** (`somewhere`). Each is in a question that varies, and some word says yes to it.
3. So each field but one is in all words where it can be (`present`).
4. **Such a field `x` gives a tight face** (`tight`). Without another field `m`, a tail that lacks `x` is a required list, and each is there once. With the empty tail, the tails that lack `x` are a tight table for the other fields. This needs no premise about classes.
5. So six faces would be tight, and step REP94 allows four.

## 3. What is needed, and what isn't

| | |
| --- | --- |
| Number of words too many | any. Three words matter only for the premise `Sorted` |
| Number of classes | four or more, any four will do |
| Tails with a field twice, or twice there | allowed. The proof shows that a tight face has none |
| Unknown fields | allowed. A face keeps only tails over its fields |
| The empty tail | needed (`empty_needed`). It is part of the condition of step REP46 |
| That spare words differ | not assumed |
| Which names the fields have | not assumed |

The first three steps hold for any words that fit together, also for the review's example. Only steps 4 and 5 use tails.

## 4. Controls

* `face_open`: a field that isn't in all spare lists gives a face that isn't tight, in a table for four fields. `face_tight` is the opposite case.
* `empty_needed`: two tails for two fields give each required list, and without the empty tail the face isn't tight.
* `three_fine`: three questions from the example leave two fields out.
* `swaps_sorted`: the premise holds in the review's example, so the theorem says something about it.

## 5. What is left

* The premise is step REP137's. With step REP138, which builds three words from three classes, the spare lists of 1,960 tails come from three words.
* That such a table doesn't exist is open. No bound changes here.

## 6. Checks and reproduction

Here, on the base above, with success: `lake build --wfail Cleap.Tests.REP139Classes` and the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build, `lake test`, `lake exe coverage`, `lake exe inventory` and the self-tests are left to CI.

```text
lake build Cleap.Tests.REP139Classes      # seconds, with step REP94 built
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
