# Step REP22 (December 2026): can the direction of an alias change whether a branch is dropped?

Brief `doc/TASK-LEAN-AFTER-526.md`, "REP22". Report `doc/reports/REPORT-REP22.md`. Started from the recorded main `699aec04`, which contains PR 532 (REP19).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Records`, `Known`, `Twin` | brief: explicit hypotheses | the definitions; they are decidable, and the tests decide them |
| `Known.canon`, `Known.sat`, `Twin.same` | brief: well-formed branches; how the relation compares with equal models | the theorems |
| `twin_alias`, `twin_ctor`, `Twin.turned`, `Twin.scoped` | brief: reachable branches (what adding bindings gives) | the theorems; `merge` for two decided unknowns |
| `mem_store`, `row_single`, `crossing_log` | brief: inspect exact stores | the theorems; `stores`, `extra_column` |
| `crossing_known`, `dropped_known`, `dropped_twin` | brief: prove invariance, with closer, context, guards and radius fixed | the theorems, on `refSolverC intervalCloser` at every radius and credit |
| `dropped_extends` | what the same argument gives for a branch that grows | the theorem |
| `tie`, `separates` | brief: a checked separation; the hypothesis isn't stronger than needed | the theorem; `dropped_both` |
| `TurnedTerm`, `search_turned`, `candidates_turned` | brief: reachable branches (whole rounds) | the theorems; `ask_same` |
| `not_twins`, `reordered`, `order_drops`, `order_search` (tests) | brief: the broader map change as a positive control | the theorems |
| `credit`, `ask_label` (tests) | brief: bounded witnessing apart from dropping | the theorems |
| No change of the search or the solver | brief, common delivery | no library module in the diff |
| Axioms `propext`, `Quot.sound` at most | L13 | `#print axioms` in the tests, `scripts/classical-free/REP22.txt` |
