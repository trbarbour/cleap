# Report: step REP158 (two absent lists with the same three fields)

29 December 2026 · Claude for Timothy Barbour · Brief REP158 in `doc/TASK-LEAN-AFTER-1379.md` (PR 1440) · Base `792233c37b65f754441c27bf58c994f6867b4e09` (`main` with #1437) · Lean 4.36.0 · New modules `Cleap/Bridge/REP158Names.lean`, `Cleap/Tests/REP158{Common,Short}.lean` · Script `scripts/rep158/joint.lean` · Trace [REP158](../trace/REP158.md)

## 1. Answer

Step REP151B left two shapes before 6,400 orders. In the first, a table for seven fields has the empty list as an extra one, and lacks two lists with the same three fields.

**This shape comes down to one search on six fields** (`no_same`). The only premise is `Excluded`: no table for six fields has the note's arrangement `x3453453503453513524` if its extra lists are the empty one, `0 1 2` and `2 1 0`, and the last two are absent. Step REP160 has to prove it. The review's program finds no such table.

The bounds of 6,399 and 6,427 orders don't move with this step alone.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The argument

1. **One list is the reverse of the other** (`reverse_of`). Call the first list `0 1 2`. Without one of the three fields, a demand is served once, and once more for each extra list that gives it. For each order of the second list this is a small system of equations. Only `2 1 0` leaves a solution, and there all four other orders are tails. This holds for any number of fields from three on. No order of multiplicities is assumed.
2. **Twelve arrangements** (`arranged`). Without the field 0, 1 or 2 the tails that aren't empty are a bijective table for six fields, so they have one of step REP111's 90 arrangements. Three that agree are together one of twelve (`joint_all`). These say which letter is in the middle, for all sets of three fields but `0 1 2`.
3. **One code** (`fits`). For each of the twelve, some three of the four other fields, in some order, give the words of the code. Leaving out the fourth gives a table for six fields with both lists still absent (`With₀.face_of`), and `Excluded` applies.

Parts 1 and 2 are stated for use by steps REP159 and REP162 as well.

## 3. Controls

* `three`: for three fields there is such a table, with `0 1 2` and `2 1 0`. So the definition isn't empty, and the argument needs the other fields.
* `joint_each`, `joint_size`: each of the twelve comes from three arrangements that agree, and has 68 words. So the list has no spare member.
* `one_way`: with the names `3 4 5` in this order only one of the twelve fits, so the choice is needed.
* `other`: with one digit of the code changed, none fits.

## 4. Cost

The three modules build in under a minute. The largest needs 5 GB, mostly for the 90 arrangements on three faces (`joint_all`). There is no certificate.

## 5. What is left

The first unmet obligation is `Excluded`, in step REP160. The other shape, five fields each with three in common, is step REP159.
