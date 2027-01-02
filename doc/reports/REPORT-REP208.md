# Report: step REP208 (at most one common field)

1 January 2027 · Claude for Timothy Barbour · "REP208 — At most one common field" in `doc/TASK-LEAN-AFTER-1635.md` (PR 1702) · Base: step REP202's branch (#1714) on `b89a8f2a82032568907d006db9ce221a1d32dafa` (#1700) · Lean 4.36.0 · `Cleap/Bridge/REP208Sets.lean`, `Cleap/Tests/REP208{Check,Fields,LessonsA,LessonsB,LessonsC,Group}.lean` · Programs `scripts/rep208/` · Trace [REP208](../trace/REP208.md)

## 1. Answer

**Proved: no table has a pattern of the largest group** (`no_table`, without a premise). The group has 5 classes with 108 patterns. So 4,285 patterns in 320 classes are left, and `remains` and `exact` say so for the patterns themselves.

**By program only: no table has a pattern of any of the 275 classes whose lists all have four fields or more.** This goes beyond the brief: it takes in the classes with two and three common fields. It is a claim of a solver, and nothing in Lean relies on it. If it is right, only the 50 classes with a list of three fields can still give a table with 1,961 tails.

**Seven fields still need 6,400 to 6,427 orders.**

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The classes

Step REP197A's program leaves 325 classes. By the number of fields that all four lists have:

| Common fields | Patterns | Classes | of these with a list of three fields |
| ---: | ---: | ---: | ---: |
| 0 | 362 | 28 | 16 (2) |
| 1 | 795 | 56 | 74 (7) |
| 2 | 1,721 | 124 | 258 (20) |
| 3 | 1,515 | 117 | 205 (21) |

So the 28 and the 56 classes are reproduced, separately. The 50 classes with a list of three fields stay apart here, because their fields needn't stand in one line (step REP202).

**The largest group** by common fields, fields with a face and lengths is a tie at 108 patterns. One has lengths 4, 4, 5, 5 and three faces in 7 classes. The other has lengths 4, 5, 5, 6 and five faces in 5 classes. This step takes the second one, which has more single-omission faces to join.

## 3. How many fields the lists share

Let `f` be the number of fields in three lists or more, and `t` of those in all four. **The lengths of the four lists add up to exactly 14 + f + t, less what the other fields lack to two lists** (`incidences`, `shared`). A field in just one list lacks one, and a field in none lacks two.

This sharpens the review's bound, which is an inequality. Its two consequences are proved as well, for lists with three fields or more:

* two lists with `a` and `b` fields need f + t of `a + b - 8` or more (`shared_least`);
* two lists with six fields, and no common field, need four single-omission faces (`six_six`).

For the largest group the lengths give 20 = 14 + 5 + 1, so each of its fields is in two lists or more.

## 4. One more restriction

A field that two lists lack has no face among step REP152's tables. **But without this field there still is a table for six fields.** Its two absent lists have four to six fields. And all its words without one more field `x` are known, if `x` has a face.

For the group this leaves about 120 words of 1,957 open, and a small search refutes the table. Such a search is a *lesson*: the known words, and the two lists, each known or in any order.

* **`Plan`, `refutes_sound`** (`REP208Sets.lean`): the kernel's search. It is step REP192's, for two sets of lists at once. A demand that some list of each set serves has room for so many words at most, and one that all lists serve has so many at least. A plan can cut a set in two.
* **`excludes_sound`** (`REP208Check.lean`): for all ways to name the fields, with faces that agree, either a lesson applies or no orders fit the rules. Then no table has the pattern.

| Class | Patterns | Choices of names and faces | Lessons | Steps |
| --- | ---: | ---: | ---: | ---: |
| `3, 3, 7, 13, 13, 14, 15` | 24 | 708 | 8 | 330 |
| `3, 3, 13, 13, 13, 14, 15` | 12 | 16 | 8 | 1,449 |
| `3, 5, 7, 11, 14, 14, 15` | 24 | 10 | 10 | 66 |
| `3, 5, 11, 11, 14, 14, 15` | 24 | 12 | 4 | 7,661 |
| `3, 5, 11, 14, 14, 14, 15` | 24 | 20 | 12 | 7,880 |

The program has two lessons for each choice, one for each field without a face, and needs just one of them to fail. It writes 42 lessons with 17,386 steps. The kernel checks them in about 4 minutes, and each takes 17 s at most. The choices take it another 90 s, in parts of 8 s at most.

## 5. Controls

* **The same group without the added condition** (`without_lessons`): known faces that agree, and the order rules, leave each of the five classes.
* **`each_needed`**: without any one of its four lessons, the check doesn't refuse the fourth class.
* **An accepted local instance** (`real_table`, `no_plan`): one lesson of the fifth class does have a table. It has 328 words for six fields and lacks `10354` and `12453`. So no plan refutes this lesson. The other lesson for the same choice does the work.
* `counted`: the five classes have 24, 12, 24, 24 and 24 patterns.

## 6. The other classes, by program

`common.py --search` asks a solver whether a table has the words that the faces don't tell. It starts with the fields that have faces, and then adds one more field at a time, in all ways. With all seven fields it is the question itself.

| Common fields | Patterns | Classes tried | excluded with five fields | with six | with all seven |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 346 | 26 | 1 | 23 | 2 |
| 1 | 721 | 49 | 0 | 49 | 0 |
| 2 | 1,463 | 104 | 1 | 100 | 3 |
| 3 | 1,310 | 96 | 3 | 92 | 1 |
| together | 3,840 | 275 | 5 | 264 | 6 |


* **Without an added field all 75 classes with at most one common field have choices left.** So the added field is what excludes them.
* Before it was used, the program had to find the eleven order rules again, which steps REP191 to REP194 prove in Lean, and to accept all 87 tables with one absent list. It does both. At first it contradicted one rule, because it didn't ask for the empty word. All results here are from after that repair.
* A second program, in C++, refuted all lessons of the group as well, and the kernel accepts its plans.

## 7. First unmet obligation

**A kernel proof for the other 270 classes with lists of four fields or more.** For 264 of the 275 classes, tables for six fields do it, as they do here. So this step's check is a way in. It has to learn a field that three or all four lists lack, and the costs are not known: one of these classes has 15,360 choices that fit the rules. Six classes need lessons about all seven fields.

After that come **the 50 classes with a list of three fields**. Neither the program nor this check says anything about them.

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail Cleap.Tests.REP208Group`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build and the self-tests are left to CI.

    lake env lean scripts/rep186/tables.lean > /tmp/tables.txt
    python3 scripts/rep208/common.py < /tmp/tables.txt                      # the counts, 15 s
    python3 scripts/rep208/common.py --search 0 1 < /tmp/tables.txt         # section 6; then --search 2 3
    g++ -O2 -o /tmp/plan208 scripts/rep208/plan.cpp
    python3 scripts/rep208/lessons.py /tmp/plan208 < /tmp/tables.txt        # writes the lessons again, 80 s
