# Step CA38P: what the clients need to know about the selection (1 January 2027)

Source: `doc/TASK-AGDA-CA38.md`, CA38P and its acceptance (PR 1701). Report `doc/reports/REPORT-CA38P.md`. Starting commit `ee6f58ca`. New files only, under `agda/clients/CA38P/`, `agda/test/refused/CA38P/` and `agda/ca38p/`, and the step's own lines in `agda/caf3/inventory/CA38P.tsv`. The modules import `Kics`, the study's shared modules and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Inventory of the private declarations reached by CA37A, B and Q | report, section 2 | the copy `renamed`: each `Hidden` module fails there |
| The same route and reply facts from public statements | `Route`, `Replies`, `Reply` | `quick-is`, `wide-is`, `cheap-reply`, `wide-reply` |
| Where public statements don't suffice | `Blocked` | `names-differ`, `exclusions-differ`, `pairs-differ`; `TalkativeNames`, `LaterExclusion` |
| The smallest additional lemmas | `Statements`: one for each function | `Holds` |
| Copies with a private rename and a changed implementation | `ca38p/copies.py` | `ca38p/recorded.txt`: `renamed-beside`, `changed-beside` |
| A fault is caught | `last-pair-beside`, `last-pair-untold` | `ca38p/recorded.txt` |
| Source names, compile costs, audit closure | report, sections 4 and 5 | `ca38p/recorded.txt` |
| No shared exports, no generator edits | the copies are outside the repository | the diff |
