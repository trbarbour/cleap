# Step CAF11: testing the audit's check of tokens (26 December)

Source: CAF11 in `doc/TASK-AGDA-CA24.md` ([PR 866](https://github.com/trbarbour/cleap/pull/866)), with its section "Acceptance"; started on Tim's request of 26 December. Report `doc/reports/REPORT-CAF11.md`. Base `01be3ec` with PR 871, which has the check itself.

The brief says that CAF11 owns only `agda/caf11/` and comes before the check. Tim had approved the check by then. So the cases that change it went into PR 871, and this step extends CAF10's trial instead of copying it: there is no `agda/caf11/`.

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| Compare the rule on names, the tokens and a clean isolated check on the seven forms | `trial.kinds` | `agda/caf10/recorded/kinds.txt` |
| Public, private unused and anonymous definitions, explicit imports, unrelated earlier helpers | The same: every case runs with the helper before and after | The same |
| Nested `with … in`, a `do` with a local `let`, overloaded literals, comments, strings | `trial.CONTROLS`; unit tests in `agda/caf2/src/SelfTest.hs` | The same; `agda/caf2/run.sh selftest` |
| Minimise each mismatch; a missed import against a harmless spelling | Report, section 3 | A control for each, with a twin |
| The present corpus: false positives, missed cases, unsupported syntax, incremental time | Report, sections 3 and 4 | The audit; the times are recorded in the report only |
| Rehearse the comparison for a change of the pin | `trial.py --agda v290`, `agda/caf10/toolchain.nix` | `agda/caf10/recorded/v290.txt` |
| Recommend an exact rule or a narrower diagnostic | Report, section 1: the rule of PR 871 | |

**Rejected: the Cubical library in the rehearsal.** Version 0.9 isn't accepted by Agda 2.9.0, and no audited module uses it.

No Agda module, no assumption and no audited root is added, so there is no inventory entry. The gate, the collector, the pin and CI are unchanged.

Checked here: everything above, `trial.py kinds` on the pin with the new toolchain file, mypy strict and the trace. The other parts of `agda/scripts/check.sh` are left to CI, since this step changes nothing that they read.
