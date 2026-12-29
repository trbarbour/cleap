# Report: step REP148 (exact charges and faces with one extra list)

29 December 2026 · Claude for Timothy Barbour · Brief REP148 in `doc/TASK-LEAN-AFTER-1314.md` (PR 1379) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` (`main` with #1375) · Lean 4.36.0 · Tests `Cleap/Tests/REP148{Charge,Single,Counts}.lean` · Script `scripts/rep148/counts.py` · Trace [REP148](../trace/REP148.md)

## 1. Answer

**All numbers of the review are right, and Lean's kernel confirms them.**

| Quantity | Number | Theorem |
| --- | ---: | --- |
| Gap of the template `early` | 4,242 | `gap` |
| Lists with a charge of 202 or more | 321 | `kept_count` |
| Choices of three with a charge of 4,242 or more together | 268,729 | `charged` |
| Of these, choices that pass the check of two faces | 13,269 | `candidates` |

| Lengths | 4 4 4 | 4 4 5 | 4 4 6 | 4 5 5 | 4 5 6 | 4 6 6 | 5 5 5 | others |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Choices (`by_size`) | 7 | 94 | 435 | 455 | 3,799 | 8,401 | 78 | 0 |

A choice is counted once, whatever the order of its lists, and lists can be equal: 414 choices have two equal lists, and one has three (these two numbers are from the script only).

**`Early.listed`**: let a table for the fields `0` to `6` have three absent extra lists, and have the words of the template `early`. Let each extra list have `1`, `2`, `3` and `4`, and none have `5`. Then the three lists are one of the 13,269 choices, in some order. **`Late.listed`** says the same for the template `late`, read backwards.

These hypotheses are the brief's. That such a table has one of the two templates, for some names of the fields, is step REP94's `two_kinds`. That no extra list has `5` is assumed here. None of the 13,269 choices is excluded or realised, so the bounds of 6,399 and 6,427 orders don't move.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The charge

The charge of a list is what it weighs with step REP112's weights, with the opposite sign. Without the field `5`, all demands together weigh exactly 4,242 more than the template. No other word of the table has a positive weight. So the extra lists make up for the gap: their charges are 4,242 or more together (`balance_charge`, for any number of extra lists).

984 lists have the four fields and lack `5`. Their charges go from 0 to 2,020, and both ends are reached (`range`). So with three lists each one has 4,242 − 2 · 2,020 = 202 or more (`Early.charges`).

## 3. The faces without `0` and without `6`

* **At least one list is left in each** (`Early.some`). A face without an extra list is tight, and four faces are tight already. Step REP94 allows no fifth.
* **If just one is left, its places are among 38** (`Early.alone`). This is step REP141's result from the classifications of steps REP121, REP127 and REP128.
* **The places are the numbers.** The template has all pairs along `0 1 2 3 4 5 6` (`template_runs`), so the order of the face is this one (`Early.order`). The place of a field is its number, or one less if it comes after the field that is left out (`rank_eq`).

`points` puts both conditions into one number: 0 for a list with the field, 1 for one without it, 2 if its places are among the 38. Each of the two faces needs 2 points (`Early.points`).

## 4. The count

Testing all choices of 321 lists one by one, about 5.6 million, would be slow in the kernel. The lists are sorted by their charge, so the innermost loop ends at the first one with too little. One run gives all numbers: each choice adds a bit in one of 14 columns of a large number, one column for each sum of length codes and one for the refused choices. `first_eq` proves that the loop adds up the right choices, and `digit` that a column can be read off. So the counts are about the plain definition: `picked` is the list of all choices of three that pass.

The 13,269 choices aren't stored, since they follow from the definition. `python3 scripts/rep148/counts.py --list` prints them. The script reads the weights and works without Lean. Its numbers are the same.

## 5. Controls

* `repeated`: `012364` twice with `4321` passes, and the mirror image for the other template.
* `bad_rank`: `012364`, `24316` and `34012` have a charge of 5,579 together, and the face without `6` is fine. Without `0` only `24316` is left, with the places `13205`. These are not among the 38, so the choice is refused.
* `light`: `012364` with `1234` twice is refused.

## 6. Cost and checks

| Item | Value |
| --- | --- |
| `REP148Charge` | 32 s |
| The count of all choices (`counted`) | about 30 s, under 6 GB |
| `scripts/rep148/counts.py` | 4 s |

Three programs of the kind of step REP141 take more than 40 minutes to build. So `REP148Single` and `REP148Counts` were checked here with step REP141's theorem `alone` and its list `places` copied as a premise. The full build is left to CI.

## 7. What is left

The first unmet obligation is to exclude the 13,269 choices, or to realise one. They are for the case of four common fields. For the lengths 4 6 6 alone there are 8,401, so a further restriction is worth more than a search for each. The faces without `0` and without `6` were used only where one list is left. With two or three lists left, nothing is used yet.
