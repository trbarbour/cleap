# Step CA39I — Replay after a confirmed text

[Brief](https://github.com/trbarbour/cleap/pull/1762) · [Report](../reports/REPORT-CA39I.md)

Base `ab819a023895d5cc5451345a831ba019b23b910b`. All three modules in
`agda/clients/CA39I/` are verified core roots. See `agda/ca39i/roots.txt`
and `agda/caf3/inventory/CA39I.tsv`. No driver or executable support.

| Requirement | Witness |
| --- | --- |
| Same query, limits and layout | Replay.run with Plan and the confirmed owner, under CA38T.Recorded.History |
| Recompute complete lines, rows and status | Right.suffix, reconstructed, accepts and unchanged |
| Complete and interrupted commands | Right.owner and CA38T.Recorded.recovers in the two branches of suffix |
| Changed cursor, missing middle line, wrong status | Controls.changed, missing and status, alongside right and intact |
| Two queries with indistinguishable first pages | Controls.one and another |
| Begin at a saved text | Controls.resumed |
| Negative control and neighbour | `agda/test/refused/CA39I/Changed.agda` |
| Separate replay costs and trust premises | Report |

The existing reader, display and recovery rules are unchanged.
