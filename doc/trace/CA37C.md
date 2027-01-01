# Step CA37C: two answers by depth on the chain (31 December)

Source: `doc/TASK-AGDA-CA37.md`, CA37C and its acceptance (PR 1637). Report `doc/reports/REPORT-CA37C.md`. Starting commit `d9903a84`. New files only, under `agda/clients/CA37C/`, `agda/test/refused/CA37C/` and `agda/ca37c/`, and the step's own lines in `agda/caf3/inventory/CA37C.tsv`. The modules import `Kics`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA36C's decision with at most two new answers | `decide`, `ask-without` | `ask-right`, `as-before` |
| The relevant depths bounded | `tidy` | `tidy-rows`; `unreachable` |
| Completeness within the class | `candidates` | `Not-by-two`; `still-apart`; `NoOutcome` |
| Opposite answers at one depth | the first counts | `first-counts`; `opposite`; `LastCounts` |
| A request that separates one answer from two | x at most 1, y isn't 0 | `two-answers`, `outcomes`; `OneOfTwo` |
| Why there is none for one draw | `one-is-enough` | its type; `ca37c/model.py` |
| Compared with all small outcomes | `Count` | `of-x`, `of-y`, `of-z`; `ca37c/recorded.txt` |
| Repeated rows where possible | report, section 5: not possible here | `ca37c/model.py` |
