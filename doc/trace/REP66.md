# Step REP66 (December 2026): a client that chooses its next test from what it has seen

Brief `doc/TASK-LEAN-AFTER-811.md`, REP66 (PR 867). Report `doc/reports/REPORT-REP66.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Tester`, `run`, `path` | brief: the exact cost model for a client that chooses its next fixed test from earlier observations | definitions; `run_congr` |
| `Tester.meets_block` | brief: a lower bound per fixed family alone is insufficient | theorem; used by all lower bounds |
| `Tester.inOrder` | the upper bounds | `inOrder_run`, `inOrder_path` |
| `Tells`, `Correct` | brief: an oracle that reports agreement only | definitions |
| `adaptive_least`, `adaptive_minimum` | brief: is the worst-case cost at least 57? | theorems |
| `View`, `Respects`, `Judges`, `JudgesTrees` | brief: an oracle that returns actual trees, kept apart from the first | definitions |
| `veil_iff`, `veiled_iff`, `mix_iff` | brief: separate witnesses that share one indistinguishable transcript | theorems, on REP38's model |
| `shared` | the same | theorem; `pairs_only` by evaluation |
| `seeing_least`, `seeing_enough`, `trees_bounds` | brief: the worst-case cost with trees | theorems |
| `sharing_bound` | brief: isolate the first missing lemma | theorem; its premise for 57 blocks is what is missing |
| `LastField.Piece.last_field` | brief: a checked obstruction | theorem, on a model of its own |
| `look_apart` (test) | brief: can the 140 separate witnesses share a transcript as they stand? | by evaluation |
| `known_least`, `known_two` | brief: a small case separating the two models | theorems |
| controls (tests) | common rules: positive and adverse controls | `Cleap/Tests/REP66Adaptive.lean` |
| `Audit/examples/Cleap.Bridge.REP66*.entry`, `Audit/examples/Cleap.Tests.REP66Adaptive.entry` | E4, I10.3: every module has one category; nothing in the library uses the study | `lake exe inventory` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the tests, `scripts/classical-free/REP66.txt` |
