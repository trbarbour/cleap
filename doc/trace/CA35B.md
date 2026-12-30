# Step CA35B: a small language of questions about dependent draws (30 December)

Source: `doc/TASK-AGDA-CA35.md`, CA35B and its acceptance (PR 1507). Report `doc/reports/REPORT-CA35B.md`. Starting commit `7e6261fa`. New files only, under `agda/clients/CA35B/`, `agda/test/refused/CA35B/` and `agda/ca35b/`, and the step's own lines in `agda/caf3/inventory/CA35B.tsv`. The modules import `Kics`, `Link`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A typed interpreter for a small source language over `bundle` | `Request`, `meant`, `Plan`, `interpret` | `interpret-right` |
| Relative questions | `y-less`, `y-not-less` | `relative`, `relative-way` |
| Absolute questions with a settled positive bound | `x-equals` with conditions on y | `settled-bound`, `absolute-way` |
| A value excluded in one branch | `not-both`, `except` | `one-exclusion`, `one-branch-way` |
| Guard on the chosen branch against a filter of the complete rows before projection | `guard-is-filter`, `bundle-is-shown` | their types, at every fuel |
| Counterexample to global substitution of a name | `renamed` | `in-the-branch`, `in-the-other`; `NameForGuard` |
| What survives at cut fuel | `Of` in `interpret-right`; `ends` | `some-rows`, `less-asked`; `SameStatus` |
| Can hidden assignments be reconstructed | `recovered`, `same-row`; `no-reader` | their types; `unknown` |
| Never weaken an unsupported question | `Plan.no-way` with `No-names`; `names?` decides | its type, `best`; `NotSupported` |
