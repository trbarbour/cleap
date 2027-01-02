# Step CA39M — How early and how late a gap of three can occur

[Brief](https://github.com/trbarbour/cleap/pull/1762) · [Report](../reports/REPORT-CA39M.md)

Base `ab819a023895d5cc5451345a831ba019b23b910b`. All nine modules in
`agda/clients/CA39M/` are core roots. See `agda/ca39m/roots.txt` and
`agda/caf3/inventory/CA39M.tsv`. No executable support.

| Requirement | Witness |
| --- | --- |
| Actual moves and no initial decisions | First.before, CA37M.first-moves and Run |
| First possible gap for F ≥ 2 | Spare.spare, Early.early, First.before and attained |
| Return to a later round or at most three answers | Rounds.bounded using CA38M.Zeros.instead |
| Ten observations, all continuations | Window, Ten.ten, Continue.continue, Cutoff.cutoff |
| Immediate and impossible cases, last gap and next observation | Controls |
| Refusal with passing neighbour | `agda/test/refused/CA39M/Nine.agda` |
