# Step CA19B: a client whose second draw depends on the first (25 December)

Source: `doc/TASK-AGDA-CA19.md`, CA19B, and "Common acceptance". Report `doc/reports/REPORT-CA19B.md`. Starting commit `c353322`, as the brief names it. New files only, under `agda/clients/CA19B/`, `agda/test/refused/CA19B/` and `agda/ca19b/`, and the step's own lines in `agda/caf3/inventory/CA19B.tsv`. The modules import `Kics` and the landed CA13H, CA14C, CA15A and CA18D. The script also uses small helpers of the scripts of CA11E and CA18D.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Implement the conditional example with a landed search and the constraint store | `Plan.conditional`; `Kics.Runtime.search`; CA15A's `by-store`, over CA13H's store | `three-words`, `by-fuel`, `by-fuel-store` |
| Two ordered branches with separate row shapes | `Plan.Branch`: each has its own `width` | `LateFirst`, `PaddedRow` |
| The exact ordered path observation for arbitrary keys, decisions and fuel | `Exact.exact-plan`; in words, `Words.by-words` | The script, 729 cases and 40 random plans |
| Order, multiplicity and cut | The equation is of whole outcomes | `MergedAnswers`, `LateFirst`, `HiddenCut` |
| Show separately how a caller requests completions | `Table.completions`, `how-many`, `table` | `four`; the 90 cases |
| Use CA15A directly, with any necessary local alias handling | `Told.told`, `told-right`, `solved-models` | `one-key`, `solver-alone`; `SolverWithoutKeys` |
| Reproduce the 729 cases, explain the 18 and 90 | `words.py`, `comparison` | Report, section 5 |
| Make all leaves return 7 | `Controls.sevens` | `by-fuel`, `early-alone`, `all-three` |
| A failing continuation that remains stopped at small fuel | `late-fails`, `all-fail`; `Words.stopped` | `late-fails-by-fuel`, `all-fail-by-fuel`; `HiddenCut` |
| Refute padding by a free bit | `Controls.not-padded` | `PaddedRow`; the script |
| Refute charging the maximum depth in advance | `Controls.not-deepest` | `DepthInAdvance`; the script |
| Identify the induction needed for a second conditional | Carried out: `Exact.exact-plan`, by induction on the plan; `any-tree` | `nested-by-fuel`, `other-key-found`; the random plans |
