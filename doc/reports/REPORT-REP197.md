# Report: step REP197 (known faces and orders of the absent lists together)

31 December 2026 · Claude for Timothy Barbour · Brief REP197 in `doc/TASK-LEAN-AFTER-1570.md` (PR 1635) · Base `e09f24f230f2c1b1ced7ee339ba192b522900799` (#1659) · Lean 4.36.0 · Tests `Cleap/Tests/REP197{Check,Both}.lean` · Trace [REP197](../trace/REP197.md)

## 1. Answer

**Both filters together leave 4,398 of step REP186A's 16,514 patterns, in 327 of 1,041 classes**, by program and under the note's rules. A class takes patterns together that differ in the order of the lists. k is the number of fields that one list lacks at most.

| Patterns (classes) by k | 0 to 2 | 3 | 4 | 5 | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| step REP186A | 5,186 (328) | 4,911 (298) | 3,787 (239) | 2,630 (176) | 16,514 (1,041) |
| the order rules alone (step REP195) | 117 (15) | 1,257 (102) | 2,702 (179) | 2,414 (156) | 6,490 (452) |
| known faces alone (step REP186's join) | 5,186 (328) | 4,573 (276) | 2,602 (169) | 1,328 (98) | 13,689 (871) |
| what neither excludes alone | 117 (15) | 1,227 (99) | 1,984 (137) | 1,160 (82) | 4,488 (333) |
| **both together** | 117 (15) | **1,179 (96)** | **1,942 (134)** | **1,160 (82)** | **4,398 (327)** |

So six classes with 90 patterns need both at once: the faces give some lists with their order, and no orders of the others fit these. For k of 5 no pattern that is left has two lists with a rule, so there the rules can't help any further.

**What is proved.**

* `refuted_sound`: a check in the kernel, `excludes`, is right for any pattern and any rules. It goes through all names of the fields and all choices of faces that agree in pairs. A list that one face gives is the same list for all fields.
* `no_table`: **one class has no table, without any premise**: `[1, 2, 7, 13, 13, 14, 14]`, where bit `j` of a number says whether list `j` has the field. The order rules alone don't exclude it.
* `no_table_both`: **conditional on one rule**, the one for two lists of four fields with two in common: `[3, 3, 12, 13, 13, 14, 14]` has no table. `neither`: each filter alone lets it through.
* `remains`: under the rules, a table with 1,961 tails has a pattern that both filters accept.

**The numbers in the table aren't proved.** `scripts/rep197/both.py` counts them, and the kernel ran `excludes` for the patterns named here only. No bound changes: seven fields need 6,400 to 6,427 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The check

The fields get the names 0 to 6 along the pairs of the table, as in step REP186, and in all ways that the pattern allows. A field that one list lacks at most has a face among 87 tables. The next face must agree with those before, and its list must have the length and the fields that the pattern says. When all fields have names, `solve` of step REP195 looks for orders of the lists that no face gives. The two patterns above take 7 to 14 seconds each in the kernel.

**Limit.** The names need four fields in each list, so `excludes` says nothing of patterns with a list of three (`short_list`). The program has no such limit. This matters for one class of 12 patterns, so `excludes` and `fits` should leave 4,410 patterns where the program leaves 4,398.

## 3. Controls

`stays`: a pattern that passes both filters. `first_fits`, `neither`: which filter does what. `among` (evaluated): both patterns are among step REP186A's.

## 4. First unmet obligation

The rules. The join puts in those of steps REP191 to REP194, and then `remains` has no premise left. The 117 patterns with k of 2 or less are step REP196's. Beyond the order rules, known faces exclude 125 classes with 2,092 patterns. `excludes` can show this in the kernel class by class. That isn't done here, since `remains` doesn't need it.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail Cleap.Tests.REP197Both`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build and the self-tests are left to CI.

    lake env lean scripts/rep186/tables.lean | python3 scripts/rep197/both.py      # half a minute

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
