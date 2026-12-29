# Step CA34A: first answers for a draw whose bound was drawn (29 December)

Source: `doc/TASK-AGDA-CA34.md`, CA34A and its acceptance (PR 1439). Report `doc/reports/REPORT-CA34A.md`. Starting commit `792233c3`. New files only, under `agda/clients/CA34A/`, `agda/test/refused/CA34A/` and `agda/ca34a/`, and the step's own lines in `agda/caf3/inventory/CA34A.tsv`. The modules import `Kics`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| An actual dependent draw of the landed bundle example | `tree-at`, `searched` | `the-offer's` |
| Name the draw site | `x-at`, `y-at`, `z-at` | `searched`, which Agda compares with `bundleᴸ` |
| Realised bound and initial bound | `drawn-below`, `searched` | `initial-bound`; `InitialBound` |
| Is a preset local to one earlier branch? | `in-every-branch`, `only-larger`, `last-is-local` | `not-equal`, `in-one-branch` |
| Supply-independent residual observation, with order and status | `mapped`, `any-two-supplies` | their types; `less-fuel` |
| A value reachable at one bound and unasked at another | `asked-in-one` | `not-one-less`, `one-less` |
| A contradictory answer | `answer-to`, `found` | `first-counts` |
| A wrong supply | `names-at` | `wrong-supply`, `right-supply`; `WrongSupply` |
| Two questions that alias: smallest witness and restricted interface | `smallest`, `shares`, `no-branch-of-its-own`; `Question`, `no-alias` | their types; `OneBranch` |
