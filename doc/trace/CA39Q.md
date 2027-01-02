# Step CA39Q — Reject before searching for two guards

[Brief](../TASK-AGDA-CA39.md#after-landing) · [Report](../reports/REPORT-CA39Q.md)

Base `fcce0ec7208645f6bdae7265abb31bf7f355acda` includes CA39A, B and C.
Private modules in `agda/clients/CA39Q/` and inventory in
`agda/caf3/inventory/CA39Q.tsv`.

| Requirement | Witness |
| --- | --- |
| Decide the threshold using the minimum | Caller.too-many, short, fits and same-counted |
| Preserve CA39B's shortcut and CA39C's order | Caller.same and preferred |
| Preserve the CA37Q priority and CA38Q full reply | Caller.carry, ask and preserved |
| Reject a missed failure, accept a tied pair | Controls, `agda/test/refused/CA39Q/Later.agda` |
| Same search choices, full results | Program and `agda/ca39q/Main.agda` |
| Independent comparisons, counts, early cuts, timings | `agda/ca39q/` including study.py, work.csv, measure.py and raw.csv |
