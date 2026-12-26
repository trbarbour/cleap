# Step REP48 (December 2026): equalities between bits as one pattern, or a contradiction

Brief `doc/TASK-LEAN-AFTER-726.md`, REP48 (PR 754). Report `doc/reports/REPORT-REP48.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Pos`, `Con`, `read`, `sat` | brief: equalities between active bit positions and literal tests, over REP37's unknowns; the scoping assumption | definitions; a bit below `none` satisfies no constraint |
| `Term`, `Entry`, `Pat`, `Row.inst` | brief: an explicit pattern | definitions |
| `normalise`, `step`, `Row.join`, `Row.subst` | brief: a finite source-level normaliser that returns a contradiction or a pattern | definitions; one pass over the constraints |
| `Solved`, `subst_adds`, `join_adds`, `step_adds`, `steps_adds` | what the correctness rests on: a name stands at its own place | theorems |
| `normalise_some`, `normalise_none` | brief: satisfaction in both directions; a contradiction means no solution, and only that | theorems |
| `inst_unique` | brief: uniqueness of the free assignment on used names | theorem |
| `same_class`, `fixed_iff` | brief: one name per free class; a class fixed by a literal | theorems |
| `count_normal`, `count_none` | brief: compare counts with explicit enumeration | theorems against `Inputs.all` |
| `guard`, `eval_guard`, `ways_guard` | brief: construct it from REP37 | theorems: REP37's own count of the same guard |
| `chain`, `chain'` (tests) | brief: transitive aliases | `Cleap/Tests/REP48Patterns.lean` |
| `unused_counts` (test) | brief: an unused position | the same file |
| `forbidden`, `reflexive` (tests) | brief: a forbidden child below a nullary tag | the same file |
| `broken`, `cycle_counts` (tests) | brief: an inconsistent cycle of tests | the same file |
| `fixed` (test) | brief: a shared class fixed by a literal | the same file |
| `no_vacuous`, `crossed_counts`, `crossed_unsolved`, `places` (tests) | common rules: adversarial controls | the same file |
| `Audit/examples/Cleap.Bridge.REP48*.entry`, `Audit/examples/Cleap.Tests.REP48Patterns.entry` | E4, I10.3: every module has one category; nothing in the library uses the study | `lake exe inventory` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the tests, `scripts/classical-free/REP48.txt` |
