# Step CAF9B: what one import of all roots checks (26 December)

Source: CAF9B in `doc/TASK-AGDA-CA22.md`, with its section "Acceptance"; started on Tim's yes of 26 December to the packages of PRs 753 and 754. Report `doc/reports/REPORT-CAF9B.md`. Base `cf83846`.

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| The current collector on disposable fixtures; the gate's reader of evidence | `trial.collected`, `gate.read_evidence`, on studies made in a temporary directory | `recorded/cases.txt` |
| One joint import against two isolated collections and their facts combined | `trial.attempt`, `trial.combined`. Nothing of CAF8 is used | The same |
| The duplicate builtin, and a valid pair of different bindings | Two cases of the first, two valid pairs | The same |
| Other global conditions of the pinned import | Report, section 3, from Agda's source; a case for each that can be made | The same |
| Shared dependencies, import orders, an empty partition | Cases of those names; each case runs in both orders | The same |
| Which facts are local, can be reconstructed, or need a joint check | Report, section 3 | |
| A last joint import over freshly built evidence; its work | `trial.last_import`, `trial.final` | `recorded/cases.txt`, `recorded/whole.txt` |
| The trust placed in interfaces; stale or incomplete evidence refused | Report, section 5; `trial.stale` | `recorded/cases.txt`, last four lines |
| No dependence on CAF8 or on a rule about declarations | The base has neither | |
| A smallest separating case, a faulty variant that is detected, a passing neighbour | Two modules that bind the same builtin; the borrower; their twins | `recorded/cases.txt` |

**Rejected: a search of the sources for numbers and texts, to find borrowers.** It would need Agda's rules for what a literal means. The interface has the answer.

**Rejected: the last import as part of a verdict.** With the rule of PR 756 it would add a second toolchain run and large files, and find nothing more.

No Agda module, no assumption and no audited root is added, so there is no inventory entry. The gate, the collector and CI are unchanged.

Checked here: the cases, the whole study both ways, and the inventory against the base. The other parts of `agda/scripts/check.sh` are left to CI, since this step changes nothing that they read.

## The rule on borrowed builtins (26 December, a change of its own)

Tim approved it on 26 December, from section 6 of the report: an audited module uses no builtin that it doesn't import.

| Requirement | Met by | Checked by |
| --- | --- | --- |
| Agda's account decides | `agda/caf2/src/Reader.hs` prints the modules whose names a module's definitions mention: lines `mention` | It compiles with `-Wall -Werror` against the pinned Agda |
| A finding in either class, wherever the module lies below a root | `borrowed` in `agda/caf2/src/Interfaces.hs`, used by the collector of CAF3 and by CAF2's tool | Five new cases of `agda/caf3/mutants.py`, one a twin; one of `agda/caf2/src/SelfTest.hs` |
| An import through another module counts | The set of all that a module reaches | The twin |
| The same in CI's two jobs | Each job applies the rule. A module whose help is in the other job is no verdict instead of a finding; both are red | Two new cases of `agda/caf8/trial.py` |
| Nothing in the study is refused | | The audit of the whole study |

**Agda's two primitive modules are exempt.** Agda loads them before every other module, so nobody has to import them.

**What it can't see:** a borrowed builtin that no definition in the interface mentions, for instance in a private definition that Agda drops because nothing uses it.
