# Step CA34C: the repeated sum, made by halving (29 December)

Source: `doc/TASK-AGDA-CA34.md`, CA34C and its acceptance (PR 1439). Report `doc/reports/REPORT-CA34C.md`. Starting commit `792233c3`. New files only, under `agda/clients/CA34C/`, `agda/test/refused/CA34C/` and `agda/ca34c/`, and the step's own lines in `agda/caf3/inventory/CA34C.tsv`. The modules import `Kics`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A shared, balanced construction by binary decomposition of q | `many`, `twice`, `long-balanced` | `shapes`, `many-uses`; `OneUseShort` |
| Agreement at q = 0 and at any q | `balanced-right`, `as-right-growing` | `no-charge`, `charged`; `run.py check` |
| Agreement under presets | `balanced-after-right`, `as-right-growing-after` | `preset`; `run.py check` |
| The representation, measured by itself | `way-down`, the requests m and n | `recorded/check.txt`, `memory.txt`, `measured.txt` |
| The solver's traversal, measured by itself | the counts of `items`, `count` and `walk` | `recorded/check.txt` |
| Peak live memory, measured by itself | `run.py memory` | `recorded/memory.txt` |
| A short builder can still produce q visits | `short-to-make`, `long-to-visit` | `ShortVisit` |
| A cap before expansion, and the ordinary fallback | `ask-capped`, `capped-right`, `capped-after-right` | `huge`, `at-the-cap`; `misrouted` in `run.py` |
| A tiny request with a huge q | run 4 with q of 1,000, 10,000 and a million | `recorded/measured.txt` |
| A case where the bounded expansion wins | run 100 and run 999 with q up to 20 | `recorded/measured.txt` |
