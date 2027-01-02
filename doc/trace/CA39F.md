# Step CA39F — A visible separator

[Brief](https://github.com/trbarbour/cleap/pull/1762) · [Report](../reports/REPORT-CA39F.md)

Base `ab819a023895d5cc5451345a831ba019b23b910b`. Modules under
`agda/clients/CA39F/` with classes in `agda/caf3/inventory/CA39F.tsv`.

| Requirement | Witness |
| --- | --- |
| Selection before ledger construction | Select.prepare, divide, find and select, `agda/ca39f/rule.md` |
| Actual constraints and disjoint sides | Right.coordinate, fixed, Partition, selected and apart |
| A spanning block defeats the candidate | Right.spans, Controls.spans and `agda/test/refused/CA39F/Free.agda` |
| Hidden separation, multiplicity and zero credit | Controls.alias, duplicate and answer |
| Carry unused credit, cap and fall back | Count.separate, combine and run |
| Four routes and selection alone | Program.served |
| Driver, roots, model, samples | `agda/ca39f/` including Main.agda, roots.txt, run.py and measure.py |
