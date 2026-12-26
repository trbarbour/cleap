# Step REP60 (December 2026): which tests decide with two environments

Brief `doc/TASK-LEAN-AFTER-754.md`, REP60. Report `doc/reports/REPORT-REP60.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `SameEnv`, `common_shared`, `common_code`, `same₂_common` | brief: transport the common-environment proof along agreement of `x` before any evaluation; Q22 | theorems, for `x` and a result of any type |
| `three_tests` | brief: do `x`, `(y, x)` and rerun decide across different environments | theorem |
| `asks`, `meets_envs` | step REP49 left the shorter lists for several fields open for two environments | theorems, for any family that meets step REP46's condition |
| `within_ends`, `sized`, `no_loop` | a run that begins again after some tosses doesn't end | theorems about readings |
| `Side`, `Others`, `Others.after`, `Others.apace`, `Others.late`, `Others.x` | brief: classify the minimal families; does one do without `x`? | theorems, for programs with no common numbers |
| `env_of`, `four_tests` | the same, about programs of step C6's language | theorems |
| `two_tosses` (tests) | brief: the two-toss example by kernel reduction, with explicit demands | kernel-checked, with the six runs written out |
| `which_bit` (tests) | a separating pair for `x` and `(x, y)` | kernel-checked |
| `which` (tests) | brief: classify the families | theorem, for all sets of the five tests |
| `Minimal`, `three_least` (tests) | brief: inclusion minimality | theorem |
| `size`, `least_size` (tests) | brief: keep cardinality separate | theorem |
| `five_fields` (tests) | common delivery: an importing client | theorem |
| `scripts/rep60/envs.py` | a second reading of the claims that shares no code with Lean | program with assertions |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP60.txt` |
