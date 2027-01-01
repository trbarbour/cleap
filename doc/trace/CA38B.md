# Step CA38B: a second guard (1 January 2027)

Source: `doc/TASK-AGDA-CA38.md`, CA38B and its acceptance (PR 1701). Report `doc/reports/REPORT-CA38B.md`. Starting commit `ee6f58ca`. New files only, under `agda/clients/CA38B/`, `agda/test/refused/CA38B/` and `agda/ca38b/`, and the step's own lines in `agda/caf3/inventory/CA38B.tsv`. The modules import `Kics`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Two excluded pairs for the same bundle | `except-two`, `two-at` in `Two`, `Searched` | `two-right` in `Rows`; `run.py check` |
| The exact class | `Guarded-by-two`, `Beyond-two` | `both-guard`, `no-two`: both directions |
| CA37Q's successes first and kept | `Caller.carry` | `as-before`; `run.py check` |
| Names for the residual condition | `Double.others`, `quick-two` | `quick-two-is`; `OneGuardForgotten` |
| A constructive refusal | `Choose.no-two` | `kept`; `still-more` |
| Order and cut against the ordinary route | `Solver`, `SolverRight` | `same-reply`, `no-difference`; `cut-off`; `CutIsComplete` |
| A minimal genuine success | `both-needed` at x ≤ 2 | `one-is-enough` at x ≤ 1; `OneIsEnoughAtTwo` |
| Collapse on a stated domain | `Small` | `one-is-enough`, `two-are-enough` |
| Duplicates, contradictions, presentations | `presentations` | `later-differs`, `same-answer`; `run.py check` |
| The time of a failed selection | report, section 5 | `ca38b/raw.csv`, `times.txt` |
