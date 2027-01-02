# Step CA39D — Reuse positive joint blocks

[Brief](https://github.com/trbarbour/cleap/pull/1762) · [Report](../reports/REPORT-CA39D.md)

Base `ab819a023895d5cc5451345a831ba019b23b910b`. The private core lives
under `agda/clients/CA39D/`, listed in `agda/ca39d/roots.txt`.
See `agda/caf3/inventory/CA39D.tsv` for audit classes.

| Requirement | Witness |
| --- | --- |
| Paid pairs with family-specific evidence | Store.For.Entry, Ordinary.Client.save and learned |
| Original occurrence keys and reversed joins | Store.For.find, Right.lookup-right |
| Packed singles, hidden names and next intersection | Direct.initial, Right.Packed.correct-find, Supplies.more and how-many |
| No retention, bounded and unrestricted | Store.put, Ordinary.spend, Regions.Regional, Run.answer |
| Equal numbers, different continuations, eviction and repeated images | Controls |
| Wrong key and passing neighbour | `agda/test/refused/CA39D/Key.agda` |
| Executable support and isolated driver | Program, `agda/ca39d/Main.agda` |
| Workload and measurements | `agda/ca39d/run.py`, `agda/ca39d/measure.py` and report |
