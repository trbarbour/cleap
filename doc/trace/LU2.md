# Step LU2 (December 2026): the finder of step M30 inside `#logic_neg_show`, in a trial that leaves the command alone

Source: `doc/reports/REPORT-LU1.md`, section 5, proposal 1. Report `doc/reports/REPORT-LU2.md`. Nothing here is part of the build.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Command.lean` `elabOrdered`, `lu2.order` | LU1 (try the finder in a copy of the command, on the client and on earlier examples) | report, sections 1 and 2 |
| `limits` | M39 and M113 (the finder needs a limit on its numbers) | `scripts/lu2/Command.lean` |
| `Found.check?`, `Checked` | no finder is trusted for a reply | `lu2_controls`; `M33First.Against.no`, `reaches_yes` |
| `noText`, `rowText` | LU1, proposal 2 (quote the constraints that conflict) | report, section 1 |
| `within`, order `capped` | LU1 (the search uses up the limit before a finder after it runs) | report, sections 1 and 2 |
| `measure.py`, `summary.py`, `summary.txt` | gains and losses beside each other, with a rule fixed before | `PROTOCOL.md` |
