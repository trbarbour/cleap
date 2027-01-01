# Report: step REP197A (the order rules hold, and what is left)

1 January 2027 · Claude for Timothy Barbour · The join of steps REP191 to REP198 in `doc/TASK-LEAN-AFTER-1570.md` (PR 1635), note `doc/NOTE-LEAN-1570-FACES.md` · Base `2fea07c93e7bbc5c30ac4232adec73a20801e5ea` (#1689) · Lean 4.36.0 · Test `Cleap/Tests/REP197AJoin.lean` · Program `scripts/rep197a/left.py` · Trace [REP197A](../trace/REP197A.md)

## 1. Answer

**All eleven order rules of the note hold** (`known`). So step REP197's filters need no premise any more, and with step REP196's star **4,393 of 16,514 patterns of four absent lists are left, in 325 of 1,041 classes** (by program).

A class takes patterns together that differ in the order of the lists. `remains` proves in Lean that a table with 1,961 tails has a pattern that all the filters accept. The number isn't a theorem.

**Seven fields still need 6,400 to 6,427 orders.** They need 6,401 exactly if no table has one of the patterns that are left (`exact`). None of these is known to have a table.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. How the steps join

| Filter | By | Patterns left (classes), one after the other |
| --- | --- | ---: |
| step REP186A | | 16,514 (1,041) |
| the order rules | steps REP191 to REP195 | 6,490 (452) |
| no star | step REP196 | 6,485 (450) |
| known faces, with the same orders | step REP197 | **4,393 (325)** |

* **The rules.** REP191 gives those for three and three fields, and for three and four with two or three in common. REP192 gives three and four with one in common. REP193 gives four and four, REP194 three and five.
* **The star** takes 125 of step REP186A's patterns. The rules already exclude 120 of these, so two classes with five patterns are new.
* **One class with a condition is now excluded without it** (`no_second`).
* **Step REP198 doesn't go in.** Its bound is for three tight faces with given tables. A pattern says which faces are tight, but not which tables they have. So the premises don't match.

`countLeft` evaluates 6,485 in Lean. The last line is counted by `left.py`, since only the kernel can run `excludes`. That check has no names for lists with three fields and so says nothing of one class with 12 patterns that the program excludes. So `patterns` in Lean should have 4,405 elements and not 4,393.

## 3. What is left

| | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| fields that one list lacks at most | 0 | 3 (1) | 109 (12) | 1,179 (96) | 1,942 (134) | 1,160 (82) |
| fields in all four lists | 362 (28) | 795 (56) | 1,721 (124) | 1,515 (117) | | |
| kinds of pairs without a rule | 1,277 (128) | 1,724 (125) | 1,236 (65) | 156 (7) | | |

**Eight kinds of pairs have no rule** (`free`). With the lengths of the two lists and the number of common fields they are 3, 6 with 3; 4, 5 with 3 or 4; 4, 6 with 4; 5, 5 with 4 or 5; 5, 6 with 5; and 6, 6 with 6. Nothing is claimed for them. In 197 of the 325 classes some field has such a face.

## 4. The review

A separate Claude session that had no part in the steps read the statements of steps REP191 to REP195 before the join was finished. It found no wrong theorem and no open premise but the rules. It repeated the note's search with its own program, 412 cases and 16 survivors, and compared the result with `rules`. It didn't check the data of the certificates, which the kernel checks. It pointed out the pairs without a rule, which no report listed.

## 5. Controls

* **`some_left`**: a pattern that passes all filters. So they don't exclude everything.
* **`star_needed`**: the lists `156`, `256`, `356` and `456` fit the rules, and known faces don't exclude them. Only the star does.
* Steps REP193 to REP197 have controls for the rules themselves.

## 6. First unmet obligation

The patterns of section 3. **241 of the 325 classes, with 3,236 patterns, have two fields or more in all four lists**, so they have two tight faces. Step REP196's program starts from these. It has excluded 11 of these classes, with 97 patterns, but not in Lean. I think that the other 230 are the next ones to try. The 84 classes with one such field or none need another start. Rules for the eight free pairs would be a second way.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail Cleap.Tests.REP197AJoin`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build and the self-tests are left to CI.

    lake env lean scripts/rep186/tables.lean | python3 scripts/rep197a/left.py      # half a minute

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
