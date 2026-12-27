# Step CAF12: repeatable checks with limited memory (26 December)

Source: CAF12 in `doc/TASK-AGDA-CA25.md` ([PR 927](https://github.com/trbarbour/cleap/pull/927)), with its section "Acceptance"; started on Tim's request of 26 December. Report `doc/reports/REPORT-CAF12.md`. Base `a5558f9` (PR 926).

CAF7 had some of what the brief asks: a killed worker, a source that was never checked, a stale interface, and a verdict that doesn't depend on the order. This step adds the rest, with a runner of its own after CAF7's. CAF7's files are unchanged.

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| Isolated checks one at a time against several at a time, over ready interfaces | `runner.check`; the interfaces are those of one run of all roots | `recorded/whole.txt`, `recorded/paired.tsv` |
| Limited memory | A heap limit for each run, and a budget for all together | `recorded/whole.txt`, `limits.txt`, `killed.txt` |
| A killed worker | `runner.classify`, `runner.may_repeat` | `cases`: four with a kill; `killed.txt`: the kernel's own kills |
| An absent result | `runner.verdict` | `cases`: never checked, lost, a refusal lost |
| Duplicate output | `runner.verdict` | `cases`: twice the same, a refusal and an acceptance, a kill reported twice |
| A stale interface from an altered fixture | Agda's own account of what it checked; the comparison byte for byte | `cases`: three stages of staleness, and a forged one |
| A repeated check can't hide a refusal | Only a shortage of memory with no other word may be repeated | `rules`: all histories of up to 5 events; `cases` |
| Missing evidence is never accepted | `TABLE` in `trials.py` lists the only two histories that accept | The same |
| Diagnostics, peak memory, seconds | `Result.report`, `repeated`, `record` | `recorded/` |
| A procedure for a change of the pin | Report, section 6 | `cases --agda v290`: `recorded/v290.txt` |

The trials notice a missing rule: `recorded/mutants.txt`, 11 of 11.

No Agda module, no assumption and no audited root is added, so there is no inventory entry. The gate, the pin, CI and the earlier harnesses are unchanged.

Checked here: everything above, mypy strict and the trace. The parts of `agda/scripts/check.sh` are left to CI, since this step changes nothing that they read.
