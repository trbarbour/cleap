# Step CA39L — Two or more queues at a reachable look

[Brief](https://github.com/trbarbour/cleap/pull/1762) · [Report](../reports/REPORT-CA39L.md)

Base `ab819a023895d5cc5451345a831ba019b23b910b`. All nine modules under
`agda/clients/CA39L/` are verified core roots in `agda/ca39l/roots.txt`.
The inventory is `agda/caf3/inventory/CA39L.tsv`. No executable support.

| Requirement | Witness |
| --- | --- |
| Global evidence on ordered selections | Evidence.restrict and observe |
| Recover clique order in a region | Separate and Order.regions-order |
| Restrict ledger entries to local places | Project.restrict-to |
| Observe exactness on fresh queues | Close.observed and sum-met |
| Turn closure and safety into endpoint equality | Compare.closed |
| Carry symmetry through the real client | Symmetry and Client.two-queues |
| Combine with the landed no-number case | Client, using CA38L.Simpler |
| Empty bridge, missing triple and repeated images | Controls |
| Refused extension to one queue and passing neighbour | `agda/test/refused/CA39L/One.agda` |
