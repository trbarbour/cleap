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

## Later: one link for each later place of a key (27 December)

Tim adopted what step CA26E had proposed: the solver isn't told any more of every pair of positions with one key, but of one link for each later position (`doc/reports/REPORT-CA26E.md`).

| Requirement | Met by | Verified by |
| --- | --- | --- |
| One condition at most for each position | `Told.told` is CA19A's `added` | `CA19A.Compile.number`: conditions and price together are the number of positions |
| The meaning stays | `told-right` is CA19A's `added-test`; its type is unchanged | `solved-models`, `fixed-word` and all later theorems, unchanged |
| Modules that rely on how `told` reduces | Two arguments written out in `CA22I.Exact` | All modules that reach `Told` are accepted |
| The comparison with the earlier conditions stays | They are in `CA26E.Pairs`, with their proof | `CA26E.Exact.same-models`, `same-rows`; `CA20B.Controls.conditions`; both `SameConditions` files |

**CA19A's conditions, and not CA26E's own.** Both have one condition for each position that costs nothing. CA19A's were there already, with their proof, so shared code gets no second version of the same thing. They differ only for a repeated key that was decided before: CA19A links the later positions to the first, and CA26E tells each one the bit. In a run of CA26E's timed cases the two can't be told apart.

`later-term`, `later` and `first` stay in `Told`, because controls of CA19B and CA23G use them.
