# Step CAF5: the activation of the Agda audit, rehearsed (24 December)

Source: section CAF5 of `doc/TASK-AGDA-PARALLEL-502.md`, assigned by Tim, with section 5 of `doc/REVIEW-AGDA-DURING-502.md`. Report `doc/reports/REPORT-CAF5.md`. Base `fc30442` (PR 500), fixed. Everything is under `agda/caf5/`. No live file is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Baseline inventory and placement diagnostics, with exit codes; stale entries apart from unclassifiable files | `rehearse.py placement` | `recorded/placement.txt` |
| Move CA11F's Program; module, driver, paths, probes; support class kept; no accepted place relaxed | `migrate.py`, step `move` | The last two lines of `recorded/placement.txt` |
| The compiled measurement and the audit | `rehearse.py full` | `recorded/full.txt`, `recorded/result.tsv` |
| Core imports support, legitimate Strict, missing entry, reclassification or deletion without a reason, unchanged entry | `rehearse.py cases` | `recorded/cases.txt`, with twins |
| First parent against the whole change; missing history; recovery | `rehearse.py history` | `recorded/history.txt` |
| Local reproduction apart from a real run | Report, sections 6 and 8 | No run of GitHub's was made |
| Migration sequence, diagnostics, rollback; tests to the owner | Report, section 7; `migrate.py`, `activation.patch` | Sent to the owner on 24 December, commit `08727da` |

## Decisions, and what was rejected

**A script for the migration, not a patch of it.** The tree moves while the queue drains. The script finds what lacks a line on the tree that it is given, and stops where a person must decide. A patch would have carried the baseline's 93 lines to a tree that needs others.

**The base comes from the event.** For a push it is what the branch was before. Rejected: HEAD^1, which misses all but the last commit, and a full history in every Agda job, which fetches much for one commit.

**No verdict if the base can't be had.** Rejected: falling back to HEAD^1, which would give the wrong comparison without a word.

**The step's own script is run**, cut out of the patched workflow, so the test can't differ from what is proposed.

**CAF3's candidate stays as it was landed**, with its record. `activation.patch` replaces it.

## Left open

- The activation, which has its own owner.
- A run on GitHub's machines, and its time.
