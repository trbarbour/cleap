# Step CAF2: the evidence for each Agda root (24 December)

Source: `doc/TASK-CAF2.md`, assigned by Tim through PR 453. Report `doc/reports/REPORT-CAF2.md`. Base `e9da3fd`. Everything is under `agda/caf2/`. The pilot, its check, CAF1's fixtures and records, the pin and CI are unchanged, and nothing was sent outside the project.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| 1: the three programs under both policies, on copies, with separate interfaces | `src/Matrix.hs`, `run.sh matrix` | `recorded/evidence.tsv` |
| 1: flags, modes, check, proof, compilation, exit and output apart | `Stage` in `src/Evidence.hs`; `claims/`; `src/Reader.hs` | One record for each stage; the type `Result` has no way to say "passed" without an exit code |
| 1: comparison with CAF1's record; the warning of 6990 | Report, section 2 | `recorded/verdicts.tsv`; `switched_off` in `run.sh` |
| 1: a warning kept apart from a fix | `Barred` against `Excluded` in `src/Classify.hs` | Strict and diagnostic rows of 6990 |
| 2: complete inventory, right stage and diagnostic, positive controls | `inventory`, `classify`, `course`, `diagnostics` | `classifierTests` in `src/SelfTest.hs` |
| 2: tests on damaged logs | `classifierTests` | `recorded/selftest.txt`, each kind at every record that it fits |
| 3: roots, fresh graphs, resolved paths, actual options, builtins and libraries | `src/Roots.hs`, `src/Reader.hs`, `src/Interfaces.hs` | `recorded/roots.tsv` |
| 3: fail on unresolved modules and silent mode changes; forbidden import and passing twin | `audit`, `breaches` | `rootTests` in `src/SelfTest.hs` |
| 3: future roots | Roots are arguments; `core-roots.txt` is only the list for `replay` | All 81 modules with the core's options were audited |
| Replay, limits, CI proposal | `run.sh replay` | Report, sections 5 to 7 |

## Decisions, and what was rejected

**Haskell, not shell.** The verdicts, stages and cases are data types, and the compiler rejects an unhandled one. Both judgements are pure functions of text, so the self-test can try them on thousands of damaged logs without running Agda.

**Options come from the interfaces.** A search of the first lines misses the library file and options that imply others. Rejected: parsing Agda's verbose output, which doesn't give the options of a module that was already checked.

**All options are compared with those of an empty core module.** Rejected: a list of dangerous options, which would have to be complete.

**The empty module has a library file of its own.** With the pilot's file, a weakened file would weaken both sides of the comparison.

**Builtins are allowed by a list in the source.** An unlisted one is a failure, because Agda accepts `Agda.Builtin.IO` from a safe module.

**A fault that Agda itself refuses gives no verdict (exit 2), not "not core" (exit 1).** Nothing was established about such a root.

**No fix of 6990 is expected in advance.** Its refusal without a warning would be inconclusive until someone has read the new diagnostic.

**The recorded roots aren't compared in `replay`.** Later steps will change the lists of imports. Being in the core is the requirement.

## Left open

- Both changes to `agda/scripts/check.sh` and CI that the report proposes.
- The time of the root checker on GitHub's machines.
