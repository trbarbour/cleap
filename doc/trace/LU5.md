# Step LU5 (December 2026): a first run from the guides, and a warning for a choice after guards

Source: `doc/TASK-LEAN-AFTER-1147.md`, LU5. Report `doc/reports/REPORT-LU5.md`. Started from main 087b1f36.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `scripts/lu5/first/runs.jsonl` | LU5 (commands, replies, time to the first result, undocumented steps; a scripted rehearsal) | report, section 1 |
| `scripts/lu5/tutorial.patch` | LU5 (a tested tutorial patch as data) | report, section 1 |
| `boundaries`, `guards` | LU5 (the grouping trap; at the offending choice) | `LU5Tests`, with pinned places |
| `Boundary.text`, `written`, `listed` | LU5 (both groupings are shown; comments aren't quoted) | `LU5Tests` `loose`, `commented`, `many` |
| `looseMeant`, `shared`, `notShared` | LU5 (both explicit groupings; unchanged meanings) | `LU5Tests`, the `rfl` and the two graphs |
| `linter.cleap.choiceScope` in `Cleap/Meta/Surface.lean` | LU5 (a syntax warning at the offending choice), on by default by Tim's choice of 27 December 2026 | `LU5Tests`: `loose`, `off₁`, `off₂`, the `mutual` block |
| `check.py same` | LU5 (unchanged meanings and locations) | report, sections 2 and 4 |
| `scripts/lu5/Count.lean`, `check.py count` | LU5 (how often it speaks) | report, section 2 |
