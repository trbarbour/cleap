# Step CA35Q: names and guards in one caller (30 December)

Source: `doc/TASK-AGDA-CA35.md`, CA35Q and its acceptance (PR 1507). Report `doc/reports/REPORT-CA35Q.md`. Starting commit `ec83b0ab`, which has CA35A and CA35B. New files only, under `agda/clients/CA35Q/`, `agda/test/refused/CA35Q/` and `agda/ca35q/`, and the step's own lines in `agda/caf3/inventory/CA35Q.tsv`. The modules import `Kics`, `Link`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Relative presets and branch guards in one user-level caller | `ask`, `carried-out` | `as-planned`, `two-routes`, `exclusion`, `relative-one` |
| Compare them | `by-preset`, `by-the-guard` | `guard-right`, `preset-right-at-1`, `agree-at-1` |
| The smallest divergence | `at-4` | `below-4`, `agree-at-1`, `later-ones`; `PresetForGuard` |
| Document unsupported requests | report, section 4 | `not-supported`, `instead`; `Weakened` |
| Reported results have the advertised meaning at the selected fuel | `Promise`, `kept`, `enough` | their types; `little-fuel`; `CutIsComplete` |
