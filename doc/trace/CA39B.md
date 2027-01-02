# CA39B. Refusal by three compulsory positive stops

[Brief](../TASK-AGDA-CA39.md#ca39b) · [Report](../reports/REPORT-CA39B.md) · [Verified core](../../agda/ca39b/roots.txt)

| Requirement | Evidence |
| --- | --- |
| Independent sufficient negative test | CA39B.Stops.early, same-stop, reject and impossible, using CA35B.keeps and CA38B.Double |
| Exact original selection including order of names and both guards | CA39B.Caller.same via CA38B.Fast.quick-two-is |
| Exact reply and refusal for every fuel | CA39B.Caller.unchanged after the unchanged CA37Q.wide |
| Bound two and the role of zero | CA39B.Controls.both, zero-ended, not-a-stop and refused CA39B.ZeroStop |
| Work, hits and misses | ca39b/model.py, ca39b/run.py, ca39b/raw.csv |
| Executable | CA39B.Program (support), ca39b/Main.agda (isolated I/O) |

Private study on #1761. No result or code from CA39A. Timing and allocation refer to route selection with equal demand. No improvement claimed for every refusal.
