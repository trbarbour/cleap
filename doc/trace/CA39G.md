# Step CA39G — The cap after the ordinary client

[Brief](https://github.com/trbarbour/cleap/pull/1762) · [Report and checks](../reports/REPORT-CA39G.md)

Base `ab819a023895d5cc5451345a831ba019b23b910b`. All six modules under
`agda/clients/CA39G/` are verified core roots in `agda/ca39g/roots.txt`.
Only the negative control under `agda/test/refused/CA39G/` is refused.
The classification is in `agda/caf3/inventory/CA39G.tsv`.

| Question | Evidence |
| --- | --- |
| Can a turn release one extra solve? | One.parallel and Regions.compare preserve the next credit while the capped whole is open. |
| What if it closes? | Whole.finish uses both safety proofs. |
| Equal total credit, both endpoints and width | Client.endpoints for CA38R.First.run and Client.width-bound |
| Eight versus nine | Controls.eight and nine, More with a passing neighbour |
| Reachable ledger | Reachable checks both cap settings at credits 8 and 20 and the two regions at 20. |

No change to CA38R or shared code. No executable support or driver.
