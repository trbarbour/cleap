# Step REP151B (December 2026): no table for seven fields lacks three lists

An addition to the plan of PR 1379, proposed by the project's coordinator after step REP151 (`doc/TASK-LEAN-AFTER-1314.md`): do the ten triples of lengths that are left. Report `doc/reports/REPORT-REP151B.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Open.Several.refuted` | one search for absent lists that are known or open, in any number | `refuted_sound` |
| `refuted₁`, one tree in place of three | the largest searches needed 10 GB, now 7 GB | `refuted₁_eq` |
| `Lesson`, `sixes`, `sevens` | contradictions for six and seven fields | `six_right`, `seven_right`, `six_dead`, `seven_dead` |
| `one`, `others` | the faces that lack one list, from step REP152 | `labelled_one` |
| `Way`, `Level.next`, `after` | coverage: every table has one of the 3,288 ways | `next_real`, `after_real` |
| `keys`, `look`, `cut`, `tells`, `sift`, `meet` | the kernel works out each number once: memory for CI | `rows_eq`, `look_eq`, `meet_eq`, `mem_sift` |
| `Way.ends`, `covers`, `covered` | each way has all words of a lesson | `told_real`, `ended_false`, `part₀` to `part₇` |
| `ordered` | the three lists can be taken in order | theorem |
| `no_long`, `none` | exclude the ten triples that step REP151 left | theorems |
| `kinds`, `next_bound` | what is left before 6,400, with steps REP140, REP138B and REP149 | theorems |
| `possible` | five fields are too few | a table for five fields |
| `lost`, `wrong` | adverse controls of both checkers | `decide +kernel` |
| `counts` | the size of the certificate | `decide +kernel` |
| `scripts/rep151b/ways.py`, `search.rs`, `tables.lean` | to find and write the certificates | none needed: the kernel checks them |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the test, `scripts/classical-free/REP151B.txt` |
