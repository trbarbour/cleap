# Step CA34B: the places of the draws, from the translation evidence (29 December)

Source: `doc/TASK-AGDA-CA34.md`, CA34B and its acceptance (PR 1439). Report `doc/reports/REPORT-CA34B.md`. Starting commit `792233c3`. New files only, under `agda/clients/CA34B/`, `agda/test/refused/CA34B/` and `agda/ca34b/`, and the step's own lines in `agda/caf3/inventory/CA34B.tsv`. The modules import `Kics`, `Link`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private description of draw sites, from existing evidence | `Site`, `sites` | `two-draws` |
| Two independent draws up to numerals | `Up-to`, `separate`, `independent` | `x-up-to`, `y-up-to`; `three-draws`; `ThirdDraw` |
| The names for the connector and a second program, no path copied | `translate`, `names` | `as-by-hand`, `runs` |
| Agreement with the emitted tree at every supply | `agrees`, `derived`, `any-two-supplies` | their types; `elsewhere`; `OtherSupply` |
| Which evidence is indispensable, by the reverse-order tree | `always-a-row`, `link-is-not-enough`, `source-is-not-enough` | their types |
| Where the registry forgets a location, and the explicit evidence | `Translated.upToᵗ`; report, section 3 | `NoCertificate` |
| What isn't covered | `Covered` | `all-covered`, `coin-not-covered`, `shared-not-covered` |
