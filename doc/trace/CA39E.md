# Step CA39E — Known zeros within regions

[Brief](https://github.com/trbarbour/cleap/pull/1762) · [Report](../reports/REPORT-CA39E.md)

Base `ab819a023895d5cc5451345a831ba019b23b910b`. Modules under
`agda/clients/CA39E/` with classes in `agda/caf3/inventory/CA39E.tsv`.

| Requirement | Witness |
| --- | --- |
| Reindex by occurrence after CA37R partition | Local.Restrict.origin, triples and local-view |
| Arbitrary order and sublists | Right.Proof.move, cell and rows-ok, Right.restricted |
| Equality with paid empty steps | Right.In-region.skip-is-empty using CA38H.OfBlocks.known-step |
| Reversed triple, unknown pair, unrelated key | Controls, `agda/test/refused/CA39E/Guess.agda` |
| Same regions, opening bounds and grants | Program.opened, one and report |
| Setup and fixed reads | Program.sweep and modes P, S, R |
| Driver, roots, model, samples | `agda/ca39e/` including Main.agda, roots.txt, run.py and measure.py |
