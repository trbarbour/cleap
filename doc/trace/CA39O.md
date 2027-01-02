# Step CA39O — An incremental limit check

[Brief](https://github.com/trbarbour/cleap/pull/1762) · [Report](../reports/REPORT-CA39O.md)

Base `ab819a023895d5cc5451345a831ba019b23b910b`.
See `agda/ca39o/roots.txt` and `agda/caf3/inventory/CA39O.tsv`.

| Question | Evidence |
| --- | --- |
| State, discard and reset | Stream.feed, finish and close |
| Split anywhere, same precedence | Right.append, whole and framed |
| Length before syntax before digits | Controls and test/refused/CA39O/Short.agda |
| Bounded header and unchanged client | Program.begin and respond |
| Character primitive and parser | Decimal.bytes and Program.probe |
| LF framing, chunks, truncation and recovery | ca39o/Main.agda and run.py |
| Memory before conversion | ca39o/measure.py, raw.csv and summary.csv |
