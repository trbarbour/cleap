# Report: step REP222 (long absent lists with few common fields)

2 January 2027 · Claude for Timothy Barbour · "REP222 — Long words with few common fields" in `doc/TASK-LEAN-AFTER-1702.md` (PR 1763) · Base `cb526640962ad5b376cf8b53934b84a122651cfc` · Lean 4.36.0 · `Cleap/Bridge/REP222Many.lean`, `Cleap/Tests/REP222{Check,LessonsA,LessonsB,LessonsC,Group}.lean` · Programs `scripts/rep222/` · Trace [REP222](../trace/REP222.md)

## 1. Answer

**No table has any of thirteen more classes, with 148 patterns** (`no_table`, without a premise). Five of them have no common field, and eight have one. All their absent lists have four fields or more. So 4,137 patterns in 307 classes are left of step REP208's 4,285 in 320 (`patterns`, `remains`, `exact`). The bounds for seven fields stay at 6,400 to 6,427.

**The check now takes a field that three or four lists lack.** Three of the thirteen classes have no field that exactly two lists lack, so step REP208's check can't say anything about them.

**By program, the same kind of proof exists for 68 of the 70 classes that were open here.** The other two need all seven fields. Section 4 has the costs.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The classes

Step REP208 counted 26 classes without a common field and 49 with one, if all lists have four fields or more. It proved five of the 49. I subtract just these five, and `apart` checks that none of the thirteen is among them.

| Common fields | Classes | Proved before | Proved here | Left |
| --- | ---: | ---: | ---: | ---: |
| none | 26 | 0 | 5 | 21 |
| one | 49 | 5 | 8 | 36 |

The thirteen, in the masks of `REP197.of`:

| Class | Patterns | Choices of names and faces | Lessons | Parts | Steps |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0, 1, 7, 11, 13, 14, 14 | 4 | 12 | 2 | 2 | 2 |
| 0, 3, 3, 13, 13, 14, 14 | 6 | 4 | 2 | 2 | 93 |
| 1, 6, 6, 11, 11, 13, 13 | 12 | 4 | 2 | 2 | 147 |
| 1, 1, 7, 11, 14, 14, 14 | 12 | 8 | 4 | 4 | 26 |
| 3, 5, 11, 11, 13, 13, 14 | 12 | 4 | 1 | 1 | 1 |
| 1, 1, 6, 10, 13, 14, 15 | 12 | 4 | 2 | 2 | 119 |
| 3, 3, 7, 12, 12, 13, 15 | 12 | 2 | 1 | 1 | 124 |
| 3, 5, 7, 10, 12, 14, 15 | 6 | 8 | 2 | 2 | 125 |
| 1, 1, 7, 11, 14, 14, 15 | 12 | 20 | 6 | 8 | 100 |
| 1, 3, 7, 13, 14, 14, 15 | 24 | 10 | 7 | 9 | 140 |
| 1, 3, 13, 13, 14, 14, 15 | 12 | 12 | 6 | 6 | 357 |
| 1, 3, 13, 14, 14, 14, 15 | 12 | 20 | 9 | 9 | 179 |
| 1, 6, 7, 11, 13, 14, 15 | 12 | 16 | 5 | 5 | 36 |

Classes share lessons, so there are 47 in all. The first class has a field in no list at all, and its table without this field lacks four lists. Parts and steps are those of their plans. I chose the classes with at most 20 choices whose lessons need at most 20 parts and 400 steps together.

## 3. The check

The argument is step REP208's. Take a field without a known face. Without it there is a table for six fields. It lacks the lists that this field isn't in, and the faces of the other fields give its words that lack one of their fields. A small search refutes it.

**`Many.refutes_sound`** is that search for any number of lists, each known up to a set of orders.

* A demand takes one word, and one more for each absent list that serves it. A state counts the words of each demand up to three.
* So the search knows which demands are full if one, two or three words are enough. Where three lists or more may serve a demand, it makes no claim, which is always right.
* `Above` and `Below` are the only facts about the lists that the search uses. They say when a demand has no room and when it needs another word. So the proof no longer goes through cases for two lists.
* A plan can cut any of the sets in two.

**`match_sound`** finds the order in which the lists of a table are those of a lesson. `excludes_sound` joins the lessons with faces that agree and orders that fit the rules. It reuses step REP208's search for names and faces unchanged (`REP208.refuted`, `REP208.never`).

## 4. What the others need

**By program only.** For each of the 70 open classes, each choice of names and faces, and each field without a face, a solver looked for a table for the other six fields.

* **68 classes: for each choice some field has no such table.** So they all have a proof of this kind.
* **Two classes need all seven fields**: `3, 5, 11, 13, 14, 14, 14`, where 8 of 20 choices pass every test for six fields, and `3, 3, 5, 13, 14, 14, 14`, where 2 of 32 do. Neither has a common field. Step REP208's solver excludes both with seven fields. I keep them as controls for any shorter argument.
* **Five of the 68 need a field that three lists or more lack**, for all their choices. Three of them are proved here. The fourth is `1, 1, 1, 14, 14, 14, 15`, whose eight lessons have plans with 3,118 steps in 54 parts. The fifth is `1, 1, 7, 11, 13, 14, 15` with 864 choices, and there the orders of all three lists are known. Two more classes need such a field for a few choices.

**Costs in the kernel.** A lesson takes 1 to 7 s here. Going through the names and faces of a class takes 5 to 30 s, and for the cheap classes that is most of the work. The other classes have lessons with many more steps, or many more choices:

| Class | Choices | Lessons | Parts | Steps |
| --- | ---: | ---: | ---: | ---: |
| 3, 5, 6, 11, 11, 13, 13 | 4 | 2 | 48 | 106 |
| 1, 3, 3, 13, 13, 14, 14 | 30 | 24 | 24 | 2,358 |
| 1, 1, 3, 13, 14, 14, 14 | 20 | 20 | 112 | 6,621 |
| 1, 1, 3, 14, 14, 14, 15 | 24 | 19 | 245 | 13,850 |
| 3, 5, 11, 11, 13, 14, 14 | 24 | 16 | 1,920 | 21,996 |
| 3, 3, 13, 13, 13, 14, 14 | 10 | 8 | 1,105 | 26,756 |

At about 7 ms a step, the last two would take the kernel some three minutes each, and a part has its own cost too. The largest numbers of choices are 952, 864, 840 and 700. I have no estimate for a whole proof.

**The case with 15,360 choices** is `3, 5, 6, 9, 10, 15, 15`, with two common fields and so outside the 70. By step REP208's solver run only 360 of its choices fall with six fields, and the other 15,000 with seven, in half an hour. So this check can't exclude it, whatever the time. Step REP204 reports it without a table as well.

## 5. Controls

* **`without_lessons`**: without the lessons the check refuses none of the three classes of the new kind.
* **`two_lists`**: these three have no field that two lists lack, and all their lessons are about three lists or four.
* **`real_table`**, **`no_plan`**: a real table for six fields lacks three lists, and its faces are those of a choice of the twelfth class. So no plan refutes this lesson, and the program took another one.
* **The empty word.** Every lesson has it among the given words. I left it out, and the solver still refutes every lesson of the thirteen classes that it refuted before. `no_empty_word` shows it in the kernel for the first lesson. So here nothing depends on it, unlike in step REP208's search for the order rules.
* **`counted`**, **`different`**: 148 patterns, in thirteen different classes.

## 6. First unmet obligation

**The 55 other classes that have a proof of this kind by program**, and a check for all seven fields for the two that need it. The first is work for the kernel and not for new theorems: `write.py` takes any class, and `--cost` measures it first. A cheaper way through names and faces would help most.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail Cleap.Tests.REP222Group`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build and the self-tests are left to CI. The kernel takes about seven minutes for this step, and under 20 s for each proof.

    g++ -O2 -o /tmp/plan222 scripts/rep222/plan.cpp
    lake env lean scripts/rep186/tables.lean > /tmp/tables.txt
    python3 scripts/rep222/write.py /tmp/plan222 < /tmp/tables.txt                            # writes the lessons again, a minute
    python3 scripts/rep222/write.py /tmp/plan222 --cost 1,3,3,13,13,14,14 < /tmp/tables.txt       # what a class would cost
    python3 scripts/rep222/survey.py 0 21 < /tmp/tables.txt                                    # section 4, for classes with up to 20 choices
