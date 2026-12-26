# Step CA20B: a plan run by one walk (26 December)

Source: `doc/TASK-AGDA-CA20.md`, CA20B, and its common acceptance. Report `doc/reports/REPORT-CA20B.md`. Starting commit `790d90c`, as the brief names it. New files only, under `agda/clients/CA20B/`, `agda/test/refused/CA20B/` and `agda/ca20b/`, and the step's own lines in `agda/caf3/inventory/CA20B.tsv`. The modules import `Kics` and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Each split once per reachable prefix, with the decisions and the fuel that is left | `Shared.shared`, `sharedC` | `Work.looks-splits`, `looks-≤`; counters in `recorded/counted.txt` |
| The solver only at reached blocks | `Shared.at-block`, `enough` | `Work.solves-≡`; `UnpaidSolve`; the counters |
| Equal to `from-store` for any plan and earlier decisions | `Shared.shared-exact`, `shared-search`, `shared-any` | the theorem; `run.py`, 2,164 requests |
| CA19A's and CA19B's guard translations related by ordered readout | `Shared.same-rows`, `same-runs`, `listed-A`, `listed-B` | `Controls.conditions`, `rows-alike`; `SameConditions` |
| A cut before a split that can't be paid for, without going through what is below | `sharedC` at `nothing`, `zero` | `Controls.unpaid-split`, `one-paid` with 2^200 blocks; `efn 60 0` against `afn 60 0` |
| Counts on a full tree, a long stem and contradictory presets | `Work.walked`, `each-branch`; `Plans.full`, `stem` | `Controls.full-3`, `stem-4`, `against-4`, `short-stem`; `recorded/counted.txt` |
| Closed control: no fuel and two open branches | | `Controls.no-fuel`, `no-fuel-counts`; `StopPerBranch` |
| A global depth check loses the early success | | `Controls.early-found`, `early-lost`; `DepthCheck`; the first fault of `run.py fault` |
| Making the plan apart from running it | `Plans` knows no fuel and no decision | the last column of `recorded/counted.txt` |
| Skipped branches aren't forced | `sharedC` | `Controls.skipped`; the last column, 0 calls for the skipped side |
| Each mutated part refused | | `ForgottenDecision`, `FreeSplit`, `not-forgetting`, `not-free` |
