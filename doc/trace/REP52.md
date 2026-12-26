# Step REP52 (December 2026): two runs, and the result before `x`

Brief `doc/TASK-LEAN-AFTER-726.md`, REP52. Report `doc/reports/REPORT-REP52.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Known`, `Fresh`, `touch` | what a run of a piece does to `x` | theorem: all of it or nothing |
| `mid`, `run_far` | brief: keep the conditioning on decisions explicit | theorems: a run stopped after some alternatives goes on from a map of the choices made |
| `early` | brief: try REP32's weighted method | theorem: `cost` of what is left of two runs, compared from the same alternatives |
| `ends` | where the result ends and `x` begins | theorem: both pieces end at the same time, alike, and both or neither with `x` |
| `Tests.y`, `Tests.xy` | brief: the implication | theorems, in one numbering of the choices |
| `sees_of`, `one_piece`, `calls_agree` | D24, D33: from trees to programs of the language | theorems: only the choices that are met matter |
| **`two_tests`** | brief: settle the conjecture | theorem, in both directions, for every client of either kind |
| `neither_alone`, `rerun_and_two` (tests) | brief: recover the incomparability witnesses first | kernel-checked |
| `which` (tests) | the exact sets of tests that decide | theorem |
| `lopsided` (tests) | brief: unequal branch depths | kernel-checked |
| `mixed`, `misplaced`, `own_or_shared` (tests) | brief: private versus shared choices, and controls | kernel-checked |
| `thrice_misses` (tests) | brief: the triple run, treated separately | kernel-checked; the rest is open (report, section 5) |
| `scripts/rep52/reruns.py` | a second reading that shares no code with Lean | program with assertions |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP52.txt` |
