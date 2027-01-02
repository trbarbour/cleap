# Step CA39N — Convert a framed character request directly

[Brief](https://github.com/trbarbour/cleap/pull/1762) · [Report](../reports/REPORT-CA39N.md)

Base `ab819a023895d5cc5451345a831ba019b23b910b`.
See `agda/ca39n/roots.txt` and `agda/caf3/inventory/CA39N.tsv`.

| Requirement | Evidence |
| --- | --- |
| Skip the large intermediate character word | Read.front, payload and parse |
| Preserve all three symbol fields | Right.parse-right |
| Relate to actual parts and texts, same strict continuation | Boundary.split, converted, same-input and same-reply |
| Empty, missing and invalid input | Controls and test/refused/CA39N/Missing.agda |
| Actual compiled replies and refusal ordering | Program and agda/ca39n/run.py |
| Conversion stage and complete process | agda/ca39n/measure.py, raw.csv and summary.csv |
