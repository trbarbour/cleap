# Step CA39K — A single final regional read

[Brief](https://github.com/trbarbour/cleap/pull/1762) · [Report](../reports/REPORT-CA39K.md)

Base `ab819a023895d5cc5451345a831ba019b23b910b`. See
`agda/ca39k/roots.txt` and `agda/caf3/inventory/CA39K.tsv`.

| Requirement | Evidence |
| --- | --- |
| Final publication only | Final.finish and Program.carried-along |
| Same state, pointwise inclusion and earlier cuts | Right.End.same, no-wider and retained |
| Enclosure at any state | Right.End.around with the two explicit CA38L premises |
| Gain, cap and earlier intersection | Controls and test/refused/CA39K/Unchanged.agda |
| Polls, work and cap | run.py and work.csv in agda/ca39k |
| Forty planes, matched demand | large.py, large.csv, raw.csv and summary.csv |
