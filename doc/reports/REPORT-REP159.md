# Report: step REP159 (two absent lists of five fields)

29 December 2026 · Claude for Timothy Barbour · Brief REP159 in `doc/TASK-LEAN-AFTER-1379.md` (PR 1440) · Base `5b5eaf5445c25f97a5a68997c05fb7dcab1bb72f` (step REP158, PR 1445, on `main` with #1437) · Lean 4.36.0 · New modules `Cleap/Tests/REP159{Cover,Long}.lean` · Script `scripts/rep159/cover.py` · Trace [REP159](../trace/REP159.md)

## 1. Answer

The second shape that step REP151B left has the empty list as an extra one, and two absent lists of five fields with three in common.

**It comes down to 106 searches on six fields** (`no_five`). The only premise is `Excluded`: for each of the note's 106 arrangements, no table for six fields has it if its extra lists are the empty one and `0 1 2 3 4`, and this one is absent. Step REP161 has to prove it. The review's program finds no such table.

**The note's 106 hints are right.** None had to be changed.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The argument

1. The three common fields are `0 1 2`, the first list also has `3 4`, and the second `5 6`. By step REP158 the table has one of twelve arrangements for all sets of three fields but `0 1 2`.
2. Without `3` and `5` the table is a bijective one, so one of `0 1 2` is in the middle (`middle_of`). That gives 36 sets of words.
3. Without `5` or `6` the second list goes, whatever its order is, and only the first one is absent. The demands stay exact (`With₀.exact` of step REP149).
4. The first list gives the names `0` to `4`, and the field that stays gets the name `5`. Read backwards, the table gives another such table for the reversed list (`Exact.back`). So each case has four tables for six fields.
5. **`covered`**: for each of the 36 sets and 60 orders of the first list, one of the four has an arrangement among the 106. The other 60 orders are these read backwards, and they have the same four tables.

The check takes one hint of nine bits for each case. The kernel refuses a wrong one, so the hints are not trusted.

I didn't rebuild the note's 360 signatures and its 32 pairs and 74 quadruples as such. The covering is stated for the cases themselves, and that is what the theorem needs.

## 3. Controls

* `wrong`: the hints of the first set, used for the second one, are refused.
* `changed`: with one digit of each arrangement changed, the first set is refused.
* `counts`: 36 sets, 60 orders, 106 arrangements, 120 orders in all.

## 4. Cost

`REP159Cover` takes 35 s and 4.3 GB, nearly all for `covered`. A first version encoded each table and searched for it among the 106. It went over 10 GB, so the hints replaced the search. `REP159Long` takes a few seconds.

## 5. What is left

The first unmet obligation is `Excluded`, in step REP161.
