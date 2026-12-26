# Step REP80 (December 2026): two fields, do nine tests with two runs decide

Brief REP80 of `doc/TASK-LEAN-AFTER-867.md` (#928). Report `doc/reports/REPORT-REP80.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Tr`, `World`, `Pc`, `run`, `skip`, `size_run` | brief: a proof after transporting to one common environment; the count that step REP70 lacked | theorems about trees |
| `nine_give` | brief: do the nine tests recover `y` and `2y` | theorem for trees, with the hypothesis `Leaves` |
| `fields`, `tr_reads`, `run_sees` | the trees are those of real programs, and both runs have one tree | theorems, for every environment of two bits and every piece |
| `Same`, `one_env`, `on_same`, `rerun_agree` | the same for programs | theorems |
| `nine_decide` (tests) | brief: decide whether the nine tests are enough | theorem, for two environments, with the hypothesis `Leaves₂` |
| `catalogue`, `all_decide`, `nine_all` (tests) | brief: distinguish sufficiency for every client from agreement on the catalogue | theorems; all 34 decide every client without a condition, the nine with `Leaves₂` |
| `Remaining`, `remaining_iff` (tests) | brief: a precise remaining lemma | the statement, and a proof that it is all that is left; the statement itself is open |
| `needed` (tests) | negative controls: no test can be left out | theorem, nine kernel-checked pairs |
| `touching` (tests) | brief: the case where the first run touches both fields | kernel-checked |
| `not_leaves` (tests) | the hypothesis does exclude something | theorem |
| `scripts/rep80/settled.py` | a second reading that shares no code with Lean, and a search where the theorem doesn't apply | program with assertions |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#guard_msgs` on `#print axioms` in the tests, `scripts/classical-free/REP80.txt` |
