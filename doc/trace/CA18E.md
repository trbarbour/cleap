# Step CA18E: what a cached round of the hybrid search may replay (25 December)

Source: `doc/TASK-AGDA-CA18.md`, CA18E, and "Common acceptance". Report `doc/reports/REPORT-CA18E.md`. Starting commit `e246aad5`, as the brief names it. New files only, under `agda/clients/CA18E/`, `agda/test/refused/CA18E/` and `agda/ca18e/`, and the step's own lines in `agda/caf3/inventory/CA18E.tsv`. The modules import `Kics` and landed steps only. The script also uses four small helpers of CA11E's script.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA16C's full footprint as a guide, for one completed band of the landed waiting search | `Rebase.Round`, with CA16C's `Run` unchanged; `Machine.first-state`, `next-state` for CA14G's `Keep` | The script, 60 random trees |
| Failed and open lookups included | CA16C's `footprint` | `barren-round`, `first-round`; `FailedQuestion` |
| Tree identity, band limits, fuel | Arguments of `same-first` and `same-next` | `limit-not-forgotten`, `step-matters`; `OtherLimit` |
| Agreement on observations | `Matches` of `asks` | `b-right-fits`, `barren-refused` |
| Compare emitted labels | `same-first` for each answer's own decisions; `same-labels` for its branches | The script compares the own decisions |
| Compare ordered deferred work | `Replay.same-owed` | `in-order`; `WaitingOrder` |
| Rebase saved branch changes on the incoming decisions | `Rebase.at`, `Machine.owed-defer` | `own-needed`; `CopiedPaths` |
| Retain unrelated caller bindings | `Machine.caller-kept` | `both-used` |
| Equivalence for one further resume, or the missing premise | `one-more`; for a replay, the premise of `next-replayed` | `goes-on`, `taken` |
| Callers that agree on all current reads and differ on a key first inspected next round | | `next-differs` |
| Copying whole old environments can fail | | `paths-not-copied`, `paused-copied`; `CopiedPaths` |
| Treating an unfinished footprint as final can fail | | `first-is-not-final`; `FirstIsFinal`; 716 cases of the finite count |
| Failure-only control | | `barren-round`, `answers-not-enough` |
| Empty-frontier control | | `coin-done`, `nothing-more`, `machine-rests` |
| No shared cache or performance claim | Report, sections 1 and 8 | |
