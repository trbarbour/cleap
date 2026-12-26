# Step CAF7: independent Agda sources at the same time (25 December)

Source: `doc/TASK-AGDA-CA19.md`, CAF7 and its common acceptance; `doc/REVIEW-AGDA-THROUGH-652.md`. Report `doc/reports/REPORT-CAF7.md`. Base `c353322` (PR 652).

## Predictions, written after one trial run and before the timed rounds

1. Two workers take 140 to 160 seconds against 270 to 290 one after another, and four save at most 10 more. **Right by the medians** (156, 289, 147). Single runs lay a few seconds outside.
2. The processor time is the same within 5%. **Right by the medians** (294 against 289).
3. All runs leave the same interfaces, byte for byte. **Right.**
4. Two workers need at most twice the memory of one Agda, under 5.5 GB. **Right** (at most 3.5 GB).
5. A study job ends about 120 seconds earlier, and the whole check gains nothing on this machine, where the audit is longest. **Right** (136 and 115 seconds; the audit 752 seconds).

## Requirements

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| The shared work and its dependency order | Report, section 2 | `recorded/one-by-one.tsv` |
| An external runner on clean copies, with separate writable interface trees | `runner.check` | `cases`, `sources` |
| Every root, warning, class, refusal and diagnostic preserved | Rules 1 to 3 of the report; the groups are unchanged | `cases` against `check.sh`; one digest of all interfaces; the last lines in `recorded/whole.tsv` |
| Not installed in CI | `trial.with_runner` edits a copy only | No file outside the step's own is changed |
| One, two and four workers; three paired rounds | `trial.sources` | `recorded/sources.tsv` |
| Processor, wall time, memory, repeated imports, worker failures | The same | The same |
| The effect on the longest job | Report, section 6 | From `agda/caf6/recorded/hosted.tsv` |
| A failing source, a missing root, a killed worker, a stale interface | `trial.cases_with` | `recorded/cases.txt` |
| Attribution doesn't depend on the order of finishing | `Result.report` | Four schedules for each case; two for the whole study |
| Adoption only with the same verdict and a real gain | Report, section 7 | |

No Agda module, no assumption and no audited root is added, so there is no inventory entry.

**The clean check at `c353322`:** `studies1`, `studies2` and the audit passed in the timed runs. The other five parts passed on this step's own tree, and so did the inventory's gate against the base.
