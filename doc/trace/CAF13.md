# Step CAF13: how much memory the study jobs need (27 December)

Source: CAF13 in `doc/TASK-AGDA-CA26.md` ([PR 975](https://github.com/trbarbour/cleap/pull/975)), with its section "Acceptance"; started on Tim's request of 26 December. Report `doc/reports/REPORT-CAF13.md`. Base `aa683e3` (PR 920).

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| The routing of PR 847, in a disposable checkout | `trials.job` runs `agda/scripts/check.sh` as it is, but for the changes in `trials.edited` | `replace_once`: each change fits exactly one place |
| Each file is assigned exactly once | `trials.dealt`, from the calls of Agda that the three jobs really made | `recorded/dealt.txt` |
| The largest files one at a time, before several at once | `job --only … --serial`, then without `--serial` | `recorded/serial.jsonl`, `together.jsonl` |
| Expected heap against measured memory, of each run and of all together | `shim.main` (GHC's own figures, resident memory), `trials.run` (the kernel's count) | `recorded/table.txt` |
| A killed worker and a file that is really wrong | `trials.CASES` | `recorded/cases.txt` |
| Evidence of a failure is kept | One record for each run, the killed ones too | The same; `recorded/short.jsonl` |
| Cancelling told apart from a lack of memory | `shim.cause` | `recorded/rules.txt`, `cases.txt` |
| The costs of repeating and of waiting, apart | `trials.table`: "waited" and "lost to kills" | `recorded/table.txt` |

Nothing of CAF12 is imported. No Agda module, no assumption and no audited root is added, so there is no inventory entry. The check, the pin and CI are unchanged, and no job was started on GitHub.

**Rejected: the first run of the three jobs as evidence.** The recorder named its files by the process number. The system uses 32,768 of these and gave some out twice within a job, so 9 of 1,532 calls were overwritten. `dealt` found it. The names now have the time too, a file is never overwritten, and the three jobs were run again.

Checked here: everything above, mypy strict and the trace. The parts of `agda/scripts/check.sh` are left to CI, since this step changes nothing that they read.
