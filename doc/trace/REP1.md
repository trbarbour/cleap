# Step REP1 (December 2026): canonical maps on two generated pairs, and on bags

Brief `doc/TASK-REP1.md` (PR 432). Report `doc/reports/REPORT-REP1.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Reading`, with `unique`, `compare_unique`, `compare_self`, `compare_trans`, `compare_back`: a structure passed by name, no class | brief REP1.1, items 1 and 2; L21 | `traceReading`; the examples of `Cleap/Tests/TraceReader.lean` (T1) |
| `derivationAt_level`, by `raise` and uniqueness | brief, "a client can actually use" | `Cleap/Bridge/TraceReader.lean` |
| `Occ`, `two_sections`, `seen_no_reading`, `swap`; `zz_valid`, `swapZz` (tests) | brief REP1.1, item 3 | T1 |
| `InStep`, `StepsWith`, with `levels`, `derivation`, `derivation_back`: two probes in step give the same tree | brief REP1.2 (matching probes; no answer lost); D33 | used by `Follows.finished`, `Follows.of_reference` |
| `Outputs`: values written and read in a generated type, as data; no instance of `GroundRead` | brief REP1.2 (a local relation, no convenient instance); D42 | `Outputs.sem_bit`, `Outputs.sem_pair_bits` |
| `Follows`, `InStep.lit`, `InStep.choice2`, `InStep.pair` | brief REP1.2; D24 | `shared_follows`, `two_follows`, at every level |
| `Derives`, `generatedReading`, `toReference_eq_compare`, `any_route` | brief REP1.2 (trace from the generated decisions, comparison with the reference) | `shared_iff`, `two_iff`, `byValue_eq` (T2) |
| `generated_places` | brief REP1.2 (places in the order of execution); Q22 | `shared_demands`, `two_demands`, `wrong_places`, `exchanged_refused` (T3) |
| `count_generated`, `length_generated`, `generated_ground` | brief REP1.2 (multiplicities); D24, D33, Q22 | `shared_counts`, `two_counts`, `shared_budget`, `two_budget` |
| The controls: a field that isn't read, a competing normalizer (tests) | brief T4 | the last part of `Cleap/Tests/GeneratedTrace.lean` |
| `Bag.Respects`, `Bag.factor`, `factors_iff`, `factor_unique` | brief REP1.3; D24, D33 | `factor_any`, `factor_isEmpty` (T5) |
| `Bag.length_not_factors`, `Bag.no_way_back` | brief REP1.3 (multiplicity can't be recovered) | `Cleap/Tests/BagObserve.lean` (T5) |
| The imports of `Cleap.Bridge.TraceGenerated` and `Cleap.Bridge.BagObserve` in `Cleap/Bridge/E9Tests.lean` | J3 of `doc/TASK-E5.md`: every bridge module is seen by the registration check | `#registration_complete` |
| Axioms: `propext`, `Quot.sound` at most; none for `Reading.compare`, `Bag.factor`, `InStep.pair` | brief, acceptance; L13 | `#print axioms` in the modules, `scripts/classical-free/REP1.txt` |
