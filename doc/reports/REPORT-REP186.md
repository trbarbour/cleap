# Report: step REP186 (four absent lists leave two crowded fields)

31 December 2026 · Claude for Timothy Barbour · Brief REP186 in `doc/TASK-LEAN-AFTER-1508.md` (PR 1570) · Base `8f0eed352104095b5b743f034b45868242512fb3` (#1618) · Lean 4.36.0 · Modules `Cleap/Bridge/REP186{Faces,Fast}.lean` · Tests `Cleap/Tests/REP186*.lean`, result in `REP186Four.lean` · Trace [REP186](../trace/REP186.md)

## 1. Answer

Step REP175A leaves four absent lists as one of its cases for 1,961 tails and seven fields. Call a field crowded if two or more of the four lists lack it. **At least two fields are crowded** (`two_crowded`). This holds for fields of any type and for every order in the lists.

So **17,064 of the 18,294 patterns are left** (1,092 of 1,194 classes). All patterns with six or seven fields that aren't crowded are excluded. The case itself isn't, and **the bounds stay at 6,400 and 6,427**.

| Fields that aren't crowded | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Patterns of step REP175A | 227 | 1,350 | 3,609 | 4,911 | 4,073 | 2,894 | 1,059 | 171 |
| Left by theorem | 227 | 1,350 | 3,609 | 4,911 | 4,073 | 2,894 | **0** | **0** |
| Left by theorem and program together (section 4) | 227 | 1,350 | 3,609 | 4,573 | 2,888 | 1,552 | 0 | 0 |

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The argument

1. **Names.** The seven fields get names along the pairs of the table (step REP126, from REP141's order). One choice serves all lists. Reading the table backwards turns the names around, so only four of the seven places for a left-out field need work.
2. **Faces.** Leave out a field that isn't crowded. The rest is a table for six fields that lacks one list at most, so it is one of 87: step REP152's tables, forwards and backwards (`face_of`). Its absent list is then known word by word, with its order.
3. **Faces together.** Two faces have to be the same without both fields, and a list that lacks both is absent from both (`agree`). `tried` goes through all choices of six faces that agree in pairs, or of all seven.
4. **Lessons.** Each choice gives known words. The absent lists that no face shows have all fields, or all but the one without a face. A search of step REP151B's kind shows that there is no such table (`lesson_sound`). There are **154 lessons with 16,868 steps**, the longest with 824.

The case with all seven faces is separate (`tried_7`). In the other one the last field is crowded, so choices that need too few or too many lists are skipped (`vain`).

**Shorter lessons.** The first set had 122,833 steps. Three things helped: a lesson serves all choices that have its words; it can be split by the letters that the unknown lists have at one place; and it can speak only of the lists without the left-out field.

## 3. A faster search in the kernel

Most time went into finding a word again and into the set of words that serve a demand. `REP186Fast` works out this set in one pass, and gets words by number instead of from a tree. `same_search` proves that it is the same search as step REP151B's. One lesson of 112 steps takes 4.5 seconds instead of 53. Other steps can use it with `refuted₃_eq`.

## 4. What the program finds beyond the theorem

`scripts/rep186/counts.py` also joins fewer faces. If the patterns are excluded for which no tables agree in pairs, **14,199 patterns (918 classes) are left** together with the theorem. By itself the program leaves 14,363 (932 classes), with 152 and 12 patterns for six and seven fields. This isn't proved here. It removes patterns with three, four or five faces only, so it can't finish the case: 5,186 patterns have two faces or fewer. With at most three fields in all lists (step REP183) it would be 13,689 patterns (871 classes).

## 5. Checks and controls

* **`one_less`**: a pattern that passes step REP175A's tests and is excluded here, and one with two crowded fields that stays.
* **`needs`**: a search doesn't end without its certificate, without its known words, or without one of its lists.
* **`needs_lessons`**: some faces do agree, and without lessons the check fails.
* **Counts.** `countLeft` is evaluated and isn't a theorem, as in step REP175A. `counts.py` counts the same without Lean:

      lake env lean scripts/rep186/tables.lean | python3 scripts/rep186/counts.py

* `scripts/rep186/search.rs` found the certificates, and `lessons.py` searches them again. Which choices to take together was found by trial, so one run finds longer ones for some lessons. Nothing relies on these scripts.

## 6. For the join

`remains` has the premises of `REP185A.remains` and the smaller set `patterns`. **First unmet obligation**: four absent lists with two crowded fields or more. The case without four words that give the spare ones is also open here.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail Cleap.Tests.REP186Four`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build and the self-tests are left to CI.

The kernel takes about 20 minutes of processor time for all test modules, in eight parallel modules. Each single proof takes 5 to 25 seconds, so a second checker that keeps what it evaluates doesn't need much memory.

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
