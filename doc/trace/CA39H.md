# Step CA39H — Monitoring a direct count

[Brief](https://github.com/trbarbour/cleap/pull/1762) · [Report](../reports/REPORT-CA39H.md)

Base `ab819a023895d5cc5451345a831ba019b23b910b`. Four verified roots
in `agda/ca39h/roots.txt`. See `agda/caf3/inventory/CA39H.tsv` for roles.

| Requirement | Witness |
| --- | --- |
| Ordinary turns, fixed strides and doubling grants | Plan.schedule and Watch.observe |
| Same total credit | Right.same-credit |
| One look within a turn, induction over schedules | Compare.split and divided |
| Stopping and no more solves | Compare.observed, watching and no-more |
| Both endpoints and payment on actual blocks | Right.better and at-credit |
| CA38R example with counts | Controls and `agda/test/refused/CA39H/Same.agda` |
| Executable support and isolated driver | Program and `agda/ca39h/Main.agda` |
| Model, reads and timing | `agda/ca39h/run.py`, `measure.py` and report |
