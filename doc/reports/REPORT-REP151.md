# Report: step REP151 (the 256 short-word combinations)

29 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-LEAN-AFTER-1314.md` (PR 1379) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e`, with steps REP150 and REP152 · Lean 4.36.0 · Modules `Cleap/Bridge/REP151Open.lean`, `Cleap/Bridge/REP151Short.lean`, `Cleap/Tests/REP151Six.lean`, `Cleap/Tests/REP151Seven.lean` · Trace [REP151](../trace/REP151.md)

## 1. Answer

All 256 combinations are impossible, and no premise is left.

* **No absent list has three fields** (`no_three`): if a table for seven fields has three absent lists, each has four fields or more.
* **10 of the 23 triples of lengths of step REP141 are left** (`sizes`): (4, 4, 4), (5, 4, 4), (6, 4, 4), (7, 4, 4), (5, 5, 4), (6, 5, 4), (7, 5, 4), (6, 6, 4), (5, 5, 5), (6, 5, 5).
* The brief allowed the classification of the lists of five fields as a premise. **The proof doesn't need it**: it takes each long list in all 120 orders.

No bound changes: seven fields need 6,399 to 6,427 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The argument

1. By step REP150 the two other lists have the three fields of the short one, and share the four others, two and two. Call the short list `0, 1, 2`.
2. The faces without 0, 1 and 2 lack no list. So each is one of the six tables of step REP62, in some order of the fields. Two of them are the same without both fields. **860 starts** are left (`starts`), and they have all words that lack 0, 1 or 2.
3. The four other fields can be shared in three ways. For each start and each way, one of the four other faces is impossible. It has six fields, lacks `0, 1, 2` and one long list, and already has the words of the start.
4. 93 sets of words, the *lessons*, are enough to see this (`covered`). For each lesson the kernel checks one search (`lesson_dead`).

Placements and renaming: the four other fields are named along their pairs, which have a linear order (`short_of`). The pairs of the short list can go round in a circle, and the starts include this. All six orders of the short list are included too, so no symmetry is used.

## 3. The search with one open list

`Cleap/Bridge/REP151Open.lean` joins two ideas: step REP128 leaves the absent list open, and step REP150 counts how many words a demand still needs. Here one absent list is known and the other is open. So one search is for all 120 orders of the long list.

| | Searches | Steps | Kernel |
| --- | --- | --- | --- |
| step REP150, for 42 lists | 42 | 384,671 | 16 minutes |
| a classification of the lists of five fields, not written (32 kinds) | 32 | about 1,500,000 | about 40 minutes, estimated |
| this step | 93 | 28,425 | about 1 minute, and about 1 minute for the starts |

The starts make the difference: the searches begin with about 150 words of a face, of which a lesson needs 60 on average.

## 4. The 256 combinations

Step REP141's solver found that six fields allow four lists of five fields beside `0, 1, 2`, up to names. They have 16 forms, and two long lists give 16 · 16 = 256 (`combinations`). All four are possible for six fields (`possible`). That the others aren't is still only the solver's result.

## 5. Controls

* **Six fields are too few** (`possible`): there a table can lack a list of three fields and one of five. So no face alone gives the contradiction. The starts are needed.
* **Mistakes are refused** (`lost`): a search without its last step, and a lesson without its first word, for five lessons.
* `counts`: 180 faces, 860 starts, 93 lessons.

## 6. What is left

The first unmet obligation is a face that lacks two lists of four fields or more, as after step REP152. The method of this step may do that too: in most patterns some faces lack no list or one, and these are known word by word.

By computer, and not proved: no table for seven fields lacks three lists of four fields or more. Then only the kind with an empty list would be left before 6,400.

## 7. Checks and reproduction

With success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP151Seven                    # about 4 minutes after steps REP150 and REP152
rustc -O -o /tmp/search151 scripts/rep151/search.rs   # only to find the certificates again: 2 minutes
python3 scripts/rep151/faces.py                       # its first lines say how
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
