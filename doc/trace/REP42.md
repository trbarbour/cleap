# Step REP42 (December 2026): one environment, two uses of a piece

Brief `doc/TASK-LEAN-AFTER-692.md`, REP42. Report `doc/reports/REPORT-REP42.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `again`, `rerun` | brief: a source-level client for each use | definitions, in C6's language |
| `again_iff_once` | brief: a shared bit result demanded twice | theorem: it says what one demand says |
| `Alike`, `New`, `Alike.trans`, `Alike.next` | compare runs whose earlier events differ | theorems: composable, and kept by demands |
| `run_reach` | what a run leaves of its environment | theorem: a state that demands of the fields reach |
| `both_env` | a run can't tell alike states apart | theorem |
| `Kept`, `code_any` | D24, D33: all clients that run the piece at each use | theorem, for an environment and a result of any type |
| **`uses_iff`** | brief: the strongest safe implication between the two kinds of clients; REP21's conjecture | theorem, in both directions |
| `fields_code`, `three_fields` (tests) | brief: using REP29 and REP32 | theorems: their orders decide these clients too |
| `two_ways` (tests) | brief: a private choice, a piece that reads a field, one that ignores it | kernel-checked |
| `no_refutation` (tests) | brief: two ways of running one piece don't refute the equivalence of two | theorem |
| `shared_not_rerun`, `rerun_not_shared` (tests) | brief: a separating pair for each implication that fails | kernel-checked |
| `three_give_rerun`, `rerun_gives_none` (tests) | brief: agreement tests of a small fragment | theorems: the exact sets of shared tests; none follows from two runs |
| `crossed_anyway`, `crossed_shown` (tests) | states of the environment that differ unseen, and the control | theorem and kernel-checked |
| `scripts/rep42/uses.py` | a second reading that shares no code with Lean | program with assertions |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP42.txt` |
