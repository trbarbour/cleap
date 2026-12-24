# Step CA11J: the shared Agda changes, one at a time (24 December)

Source: `doc/TASK-AGDA-AFTER-474.md`, "Joint review after landing", and `doc/REVIEW-AGDA-THROUGH-488.md`, sections 1, 3 and 4 with "Dispatch". Tim agreed to the four proposals of REPORT-CA10J section 7 on 24 December. He also chose CA11C's compressed trie as the second store, with the list and today's strict `join` kept as the reference. One owner makes the changes, each in a PR of its own, and the checks are repeated after each.

| Change | Taken from | Checked by |
| --- | --- | --- |
| 1. The strict control is frozen: CA10J's strict searches are CA11B's copy, which doesn't change with the runtime | `agda/ca11b/1-freeze.patch` | `check.sh`; `ca10j/joint.py check`; `ca11b/demand.py check` |
| 1. CA8's report and `agda/scripts/measure.py` say what their memory figures are | `agda/ca11i/proposed/` | The two patches applied as they stand |
| 1. Live-memory statements in the reports of CA10D, CA10F and CA10J | REPORT-CA11I, section 5; REPORT-CA11B, section 5 | `agda/ca11i/recorded/sampling.txt` |
| 1. Frequent collections are frequent: `-F0.01` in `ca10c/measure.py` and `ca10f/run.py`, whose options `ca10j`, `ca11f` and `ca11h` use | REPORT-CA11I, section 6 | |

## Decisions, and what was rejected

**Old figures stay in the reports, beside the corrections.** They were measured as described. A reader who follows a link to them should find both.

**Trials that have done their work are replayed at a commit that still has the text they change.** `ca11b/demand.py trial` and `ca11i/run.sh proposed` apply patches that change 1 has now applied, so on this tree they stop and say so. Their recorded runs are on `c524fd6a` (REPORT-CA11B, section 9) and on CA11I's base `fed8504`. `ca10j/joint.py trial` needs the runtime's `join` as it was on CA10J's base `fcaae8ca`, and change 1 leaves that alone.

## What was run

| Change | Command | Result |
| --- | --- | --- |
| 1, before it | `ca11b/demand.py trial` | Passed on `07b11079` merged with `fc30442` |
| 1 | `check.sh studies1 studies2` | Passed: 117 files of clients and refusals in the second part |
| 1 | `ca10j/joint.py check` | 3,024 runs, 12 counts of steps |
| 1 | `ca11b/demand.py check` | 8,280 runs, 384 cases of the model |
| 1 | `caf2/run.sh roots` on the core-mode modules of CA10J (without `Program`) and CA11B | Exit 0 |
