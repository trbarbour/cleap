# Report: step REP202 (the twelve patterns with a list of three fields)

1 January 2027 · Claude for Timothy Barbour · "REP202 — Account for the twelve" in `doc/TASK-LEAN-AFTER-1635.md` (PR 1702) · Base `b89a8f2a82032568907d006db9ce221a1d32dafa` (#1700) · Lean 4.36.0 · `Cleap/Bridge/REP202Line.lean`, `Cleap/Tests/REP202Check.lean`, `Cleap/Tests/REP202Twelve.lean` · Program `scripts/rep202/short.py` · Trace [REP202](../trace/REP202.md)

## 1. Answer

**The difference is one class of twelve patterns, and no table has one of them** (`no_table`, without a premise). So step REP197A's program was right to leave 4,393 patterns and not 4,405.

In this class the four absent lists have the fields `01246`, `01356`, `23456` and `456`. In the masks of `REP197.of` it is `3, 3, 5, 6, 13, 14, 15`.

**The program had a gap in its argument, though.** It took for granted that the seven fields stand in one line. With an absent list of three fields they needn't: these three can form a ring, where each comes before the next. Step REP202 tries the rings too.

`remains` and `exact` are step REP197A's theorems with the new check. **Seven fields still need 6,400 to 6,427 orders.**

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. Where the checks differ

`REP197.excludes` first asks for four lists with four fields or more, and else says nothing. By program, among step REP186A's 1,041 classes:

| | Patterns | Classes |
| --- | ---: | ---: |
| a list has three fields | 7,775 | 460 |
| of these, the order rules leave | 570 | 53 |
| of these, known faces with the rules leave | 558 | 52 |
| and without a star | 553 | 50 |

So the order rules exclude 407 of the 460 classes alone, without any faces. **Faces matter for just one class**, and that is the whole difference.

**Nine other classes, with 136 patterns,** are excluded by faces alone if the fields stand in line. The order rules exclude all nine, so nothing depends on this. Step REP186's number of patterns that faces alone leave, 13,689, does contain this assumption. The control `short_list` is one of the nine and not the class of twelve.

## 3. The missing lemma

Take two fields. One of them comes before the other in a pair that the table has (`one_of_two`). If all absent lists have four fields or more, these pairs put the fields in a line.

**`line_or_ring`**: if one list has three fields, and the others have more, then the fields stand in one line, or the three fields of the short list form a ring. In a ring each other field is before all three or after all three.

**`places`**: so the fields have the names 0 to 6 along a line, and a ring has the names k, k + 1, k + 2 with k from 0 to 4. The pairs run along the line, but for one: the last field of the ring comes before its first.

**A ring does occur** (`ring_occurs`). The table with `01`, `12`, `20`, `021` and `102` for three fields lacks `012` alone. So there is no lemma that puts all fields in line.

## 4. The check

`excludes` takes patterns with at most one list of three fields, if no field is missing from that list alone. For each of the six ways, in line or with one of five rings, `refuted` tries the names and the faces as step REP197 does.

* **The faces have their own order.** Without a field of the ring the other six stand in a line. So step REP152's tables apply, in that order (`face_of`).
* **Two faces agree** if they are the same without both fields, and if they have the same lists in the same order (`agreed`).
* **`excludes_sound`**: if the rules hold, a pattern that the check refuses has no table, in any order of the fields.

It is also faster than step REP197's check. The fields with faces get their names first, and two fields with the same mask get theirs in order. The build writes the table of faces as numbers, and the kernel checks them once (`table_eq`, 16 s).

For the twelve, by program: in line there are 772 choices of names and faces that agree, and none has orders that fit the rules. In a ring no faces agree. In the kernel the line takes about two minutes, in 14 parts of at most 18 s (`line`). The five rings take 11 s together (`ring`).

## 5. Controls

* **`was_left`**: step REP197A's filters do leave this class.
* **`needs_both`**: without the order rules the check doesn't exclude it.
* **`short_list`**: step REP197's control. The new check refuses it, the old one doesn't, and the order rules do so alone.
* **`passes`**: the class `3, 3, 5, 6, 13, 15, 15`, which differs in one mask, isn't refused.
* **`shared_order`**: two faces that agree no longer do so if one has their common absent list backwards.

## 6. First unmet obligation

The 325 classes that are left, as before. Section 3 of step REP197A's report divides them. A class with a list of three fields can have a ring, and further arguments about it have to allow for that. The check says nothing if two lists have three fields, or if a face lacks only the short list. No class is left open by the kernel for that reason alone: the program, with the fields in line, leaves them too.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail Cleap.Tests.REP202Twelve`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build and the self-tests are left to CI.

    lake env lean scripts/rep186/tables.lean | python3 scripts/rep202/short.py      # 20 s
