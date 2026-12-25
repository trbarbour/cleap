# Step REP11 (December 2026): REP5's four tests, as generated queries

Brief `doc/TASK-LEAN-AFTER-476.md`, REP11. Report `doc/reports/REPORT-REP11.md`. `Q` is `Cleap/Tests/REP11Queries.lean`, `W` is `Cleap/Tests/REP11Witnesses.lean`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `see`, `Seen`, `SeesSame` | brief, item 2: what precisely the generated observer reveals | `Follows.see_run`; `outR_round` (Q) |
| `Origins`, `origins_of` | brief, item 3: a separate place map | `coinSites`, `tosses_origins` (W); `oneSite` (Q) |
| `unlabel`, `target_unlabel`, `follows_labels` | brief, item 3: are the labels in the generated program? | `exchange`, `no_common_origins` (W) |
| `sees_iff_agree` | brief, item 2: directions, waiting places, unused alternatives; D24, D33 | used by all theorems of W |
| `Queries`, `Queries.same_iff`, `queries_iff_clients` | brief, items 1 and 2: four premises, no automatic congruence; Q22 | `outQ`, `inQ`, `diagonal_same`, `diagonal_clients` (Q) |
| `follows_swap`, `seq2_andThen` | brief, item 1: one shared scrutinee | `outX_follows`, `outX_shares`, `outR_shares` (Q) |
| `outTwice`, `twiceT` (Q) | brief, item 1: negative control | `twice_refused`, `twice_mixes`, `outTwice_apart` (Q) |
| `Branches`, `Alike.branch` | brief, items 2 and 3: the strongest proof for witnesses with `if` | `orderedQ`, `crossedQ`, `lateXYQ`, `lateYXQ` (W) |
| `Plain`, `Finishes`, `complete_iff_sees`, `rounds_iff_clients` | brief, item 4: a complete round | `outQ_complete`, `diagonal_rounds` (Q) |
| `Twin`, `sees_equal_budget`, `agree_equal_budget`, `round_level` | brief, item 4: equal budgets from each side's reached steps | `reverse_equal_budget`, `cut_round`, `budgets_apart` (Q) |
| `constructor_tells`, `identities_tell`, `identities_more` | brief, items 3 and 4: what is beyond the bridge, and less or more information on the generated side | themselves (Q, W) |
| Axioms: `propext`, `Quot.sound` at most | L13, D29 | `#print axioms` in the modules, `scripts/classical-free/REP11.txt` |
