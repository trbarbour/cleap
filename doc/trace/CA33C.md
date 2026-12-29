# Step CA33C: a charge known before the draws, written out as a sum (29 December)

Source: `doc/TASK-AGDA-CA33.md`, CA33C and its acceptance (PR 1378). Report `doc/reports/REPORT-CA33C.md`. Starting commit `5a3df3da`. New files only, under `agda/clients/CA33C/`, `agda/test/refused/CA33C/` and `agda/ca33c/`, and the step's own lines in `agda/caf3/inventory/CA33C.tsv`. The modules import `Kics`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private offer for a natural known before the draws | `Written.own-offer` | its type; `the-generator's` |
| Multiplication by it as a sum in the package language | `uses`, `long` | `uses-value`, `long-value`; `OneUseMore` |
| Agreement with `CA31A.Charge` | `own-right`, `own-after-right` | their types; `ca33c/run.py check` |
| Against CA32B at 0, 1, 2 and a new charge | `own-is-dispatched`, `own-after-is-dispatched` | their types; `known`, `new`; `AnotherProgram` |
| Presets | `ask-own-after` | `own-after-right`; `preset`; the compiled comparison |
| A large coefficient | `large` | the compiled comparison at 100 and 1,000,000; `TooDear` |
| A bounded fallback before the sum is made | `ask-up-to`, `up-to-right` | `at-the-limit`; the count of terms made in `run.py`; three wrong limits in `run.py fault` |
| Setup measured by itself | the request `s` | `recorded/measured.txt` |
| The missing law of the generator | report, section 5 | `more-uses`, `not-one-tree` |
