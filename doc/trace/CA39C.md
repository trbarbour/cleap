# Step CA39C — Tied guards

[Brief](https://github.com/trbarbour/cleap/pull/1762) · [Report](../reports/REPORT-CA39C.md)
· Base `ab819a023895d5cc5451345a831ba019b23b910b`

| Task | Checked by |
| --- | --- |
| Order of successful pairs, including names | Order.first-route on CA38B.Fast.quick-two |
| Free final depth, shorter draws and fixed extras | Last.forced, attains, unique, unchanged, suffix and earliest |
| Distinct minima through bound four | `agda/ca39c/orders.py` |
| Three-point tie and CA37Q priority | Controls.written and reversed |
| Two-guard tie | Controls.unavailable, all-tied and selected |
| Negative control beside a passing neighbour | `agda/test/refused/CA39C/Later.agda` |

All three modules under `agda/clients/CA39C/` are verified core, listed in
`agda/ca39c/roots.txt` and classified in `agda/caf3/inventory/CA39C.tsv`.
No shared change, support module or driver.
