# CA39J. Recovery interrupted during replacement

[Report](../reports/REPORT-CA39J.md) · [Core roots](../../agda/ca39j/roots.txt) · [Disposable experiment](../../agda/ca39j/interrupt.py)

| Requirement | Evidence |
| --- | --- |
| Complete records, unfinished suffix and discarded characters | CA39J.Replace.Image, recover, correct |
| Single writer and explicit interruption points | Phase, visible, attempt, simulates and the report's filesystem assumptions |
| Repeated recovery, then a partial or complete append | invariant, restart, append-cut, after-retries, published |
| Unsafe append and passing neighbour | CA39J.Controls.glued and once, refused CA39J.Glued |
| Process exits including during the second recovery | interrupt.py, with the Linux observations in the report |

Run `python3 agda/caf3/gate.py inventory --base ab819a023895d5cc5451345a831ba019b23b910b` and `scripts/check-trace.sh`. On a Nix host run `agda/caf2/run.sh roots clients/CA39J/Controls.agda clients/CA39J/Replace.agda` and `CLEAP_AGDA_BASE=ab819a023895d5cc5451345a831ba019b23b910b agda/scripts/check.sh`. No changes to the display, parser, production recovery or filesystem policy.
