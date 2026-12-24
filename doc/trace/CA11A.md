# Step CA11A: the answer interface apart from the search (24 December)

Source: [`doc/TASK-AGDA-AFTER-474.md`](../TASK-AGDA-AFTER-474.md) (PRs 476 and 481), CA11A. Report [`doc/reports/REPORT-CA11A.md`](../reports/REPORT-CA11A.md). Base `fed85041`. New files only: `agda/clients/CA11A/`, `agda/test/refused/CA11A/`, `agda/ca11a/`, the report and this page.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Split the observation types and the list-only score lemmas, on a disposable copy | `ca11a/proposed.patch`: `Kics.Outcome`, `CA9C.Lists` | `split.py check`; the study's check on the copy |
| Re-export for old clients | `Kics.Runtime`, `CA9C.Observers`, `CA9C.Partial` | Every old module accepted on the copy |
| A reproducible patch | `split.py copy`, which allows no offset | Applied by each command of `split.py` |
| Minimum changes to generated-code checks, snapshots and replay scripts | The rest of the patch; report, section 7 | Those checks and scripts, run on the copy |
| A consumer of two providers of one expression, with no query, tree or scheduler | `Consumer`, `Report` | Agda; refused `TwoExpressions` |
| Source and generated imports | `split.py check` | Against a list of allowed modules, before and after |
| A control that imports the scheduler indirectly | Planted in `CA9C.Lists`, unused and used, with an allowed twin | `split.py check` fails unless it is caught |
| A score | `Consumer.common-total` | Agda; compiled |
| A position lookup on duplicate answers | CA10A's `places`, on the pair of zeros | Compiled: `Both` gives 1 0, `Left` 0 1 |
| An absence query | `Consumer.ask` | Agda; compiled, all three verdicts |
| Why an empty cut can't give it | `Controls.cut-says-nothing`, `empty-cut-unknown` | Agda; refused `AbsentAfterCut` |
| Evidence kept at run time | Nothing erased; `places` and `ask` compute with it | The places of equal answers |
| Cost of linking each provider | `Bare`, `Source`, `Left`, `Both`, `Stored` | `split.py link`, `samples.csv` |
| Verified core and executable support told apart (PR 481) | `Consumer`, `Empty`, `Controls`; the other seven are support | `caf2/run.sh roots` on each class |
| The shared runtime unchanged | New files only | The PR's list of files |

## Assumptions of the proofs

None beyond the core: `--safe`, `--cubical-compatible`, no postulates, nothing erased. The drivers, which `split.py` writes on its copy, postulate input and output. Trusted: Agda 2.8.0.2, its dependency graph and GHC backend, GHC, and `split.py`.

## Decisions, and what was rejected

**A patch, and not a script of edits.** CA10A's trial was made with `sed`. A patch can be read in review and applied by itself.

**The moved names are re-exported.** Editing every client would touch more than a hundred files for no gain. Only clients that want the separation import the new modules.

**The list of allowed modules is closed.** A list of forbidden ones would miss a new module of the search.

**Both graphs are checked.** An import that nothing uses isn't in the generated code, and one in the source alone still brings the module's text into what a reader must trust.

**A verdict with three cases.** With two, a run that was cut would have to say something that its evidence doesn't.

**`Empty` has its own empty cut.** CA10A's is in a module that imports the search, and would have put it into the program.

**Proofs and printing are in separate modules.** `Controls` first took its example from `Bare`, which prints. PR 481 forbids the core to import such a module, so the example went to `Empty`.

## Left open

Applying the patch, which is for the joint review. Moving `Query` away from the generated programs.
