# CAF26. Observe the I52 split and I51 progress

[Report](../reports/REPORT-CAF26.md) · [Brief](../TASK-AGDA-CA39.md#caf26)

| Question | Evidence under agda/caf26 |
| --- | --- |
| Duration, waits, machine minutes, overlap and verdict through #1761 | collect.py, jobs.tsv and observe.py (measures and summary) |
| Repeat through #1771 with overlapping jobs clipped at the cutoff | repeat.py and repeat.tsv |
| Reporter cadence for the three instrumented parts | progress.tsv and observe.py (progress) |
| Missing or stale fourth share and passing neighbour | faults.py (fourth) |
| Reporter loss with passing and failing generator | faults.py (reporter), using CAF25 on temporary copies |

The report separates two pilot runs from twelve after landing. Recheck at twenty or at 1,600 seconds of job execution. No Agda sources, audit roots, workflow or policy changes.
