# Step REP49 (December 2026): two pieces, each in an environment of its own

Brief `doc/TASK-LEAN-AFTER-726.md`, REP49. Report `doc/reports/REPORT-REP49.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `pad`, `pad_agree` | the client's choices have different numbers beside different environments | theorem: unused numbers are unseen |
| `Kept₂`, `World₂` | step REP42's invariant, for two environments | definitions |
| `env_start` | the two environments are alike at the start | theorem, from the clients that ask for `x` alone |
| `code_envs₂` | D24, D33: all clients that run the piece at each use | theorem, for equally many numbers |
| `run_once` | brief: check the converse by a client sharing the first execution | theorem: such a client, for every environment and piece |
| **`envs_iff`** | brief: does agreement of the shared-result clients imply agreement under repeated use | theorem, in both directions, for any types |
| `envs_tests`, `envs_bits_iff` | brief: begin with one bit and two uses | theorems: finitely many tests; four for one bit |
| `needs_x`, `x_needed_by_runs`, `four_needed` (tests) | the least set of the tests | kernel-checked pairs; theorem: exactly all four |
| `constant_field`, `shared_or_own` (tests) | brief: a constant field, a shared coin, independent coins | kernel-checked |
| `swapped_unseen` (tests) | environments with different numbers and another order | kernel-checked |
| `use_modes` (tests) | brief: a difference between use modes on one program is no separation | kernel-checked |
| `hidden_x` (tests) | brief: keep both environments visible to clients | kernel-checked: without `x` the theorem fails |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP49.txt` |
