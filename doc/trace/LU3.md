# Step LU3 (December 2026): a desk for three people over four days

Source: `doc/TASK-LEAN-AFTER-1033.md`, LU3. Report `doc/reports/REPORT-LU3.md`. Started from main 2d490bf5.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Desk`, `desk`, `base` | LU3 (three people, four days, different daily demands, a fixed assignment) | `Cleap/Bridge/LU3Client.lean` |
| `scripts/lu3/PROTOCOL.md` | LU3 (withhold five edits from development) | its commit is before the client's, and the client's before the runs |
| `possible`, `allows`, `only` in `check.py` | LU3 (check feasibility independently; validate each displayed schedule) | report, section 2 |
| `Desk.adaMonday`, `LU3Repeat.hours` | LU3 (ask for a particular value) | `LU3Tests`; report, section 3 |
| `Desk.less?`, `Desk.more`, `LU3Repeat.another` | LU3 (an alternative plan) | theorem `LU3Tests.another`; report, section 3 |
| `deskBare` | LU3 (exercise an omitted rule) | `LU3Tests`, last request; report, section 4 |
| `LU3Repeat.tight`, `loose` | LU3 (a mixed choice/guard expression) | report, section 6 |
| `scripts/lu3/Repeat.lean` | LU3 (record where a person has to repeat the problem) | report, section 5 |
| Axioms `propext`, `Quot.sound` | L13 | `LU3Tests` (`#print axioms`), `scripts/classical-free/LU3.txt` |
