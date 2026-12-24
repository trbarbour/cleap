# Step CAF3: a two-class audit for Agda (24 December)

Source: section CAF3 of `doc/TASK-AGDA-AFTER-474.md`, assigned by Tim, as revised by PR 481. Policy: `doc/ARCHITECTURE.md`, "Agda audit classes and strictness". Report `doc/reports/REPORT-CAF3.md`. Base `79a7bbc`. Everything is under `agda/caf3/`. CAF2, the core's list of builtins, the study, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| 1: CAF2 on the 68 roots, revision and closures | Report, section 2 | `recorded/caf2-*.tsv` |
| 1: all project paths; roots apart from dependencies; paths apart from first lines | `inventory/`; `scan`, `against_tree`, `uncovered` in `gate.py` | Self-test; mutants "a new module without a line", "a root made a module that no root reaches" |
| 1: moved, new, deleted, reclassified; explicit change; concurrent additions | `changes/`, `against_base`, `propose`; a file for each step | Mutants on dropped roots and on support |
| 2: the two Programs as support, refused as core | `inventory/CA10F.tsv`, `CA10J.tsv` | `recorded/result.tsv`; mutant "the two programs declared core" |
| 2: drivers, provisional, refused, adverse with reasons; unknown paths fail | The kinds of `gate.py`, `misplaced` | Self-test |
| 3: fresh graphs, paths, effective options; CAF2's checks in both classes | `src/Collect.hs`, on CAF2's modules | Mutants on warnings, library files, two places |
| 3: the importer's own permissions at each import; order and cache | `judge` | Mutants on core and support; `orders` in `mutants.py` |
| 4: machine-readable results; the path; exit codes | `result_file`, `reached`, `NoVerdict` | `recorded/result.tsv`, `recorded/mutants.txt` |
| Acceptance tests | `mutants.py` | `recorded/mutants.txt` |
| The compiled count and sum; the first answer | `count.py` | `recorded/count.txt` |
| CI candidate, missing part, both exits, documentation route, cost | `candidate.patch`, `ci_trial.py` | `recorded/ci_trial.txt`; report, section 7 |

## Decisions, and what was rejected

**Haskell collects, Python judges.** The facts need Agda's own library. The rules need the repository and Git, and are pure functions of the evidence, so a self-test tries them without Agda. Rejected: changing `Roots.hs`, which the brief keeps as a reference.

**Each import is judged by its importer.** The core's closure is then clean by induction on its depth. Rejected: a list of builtins for each root, which would lend a support root's permission to the core below it.

**An entry for every file, not a list of roots.** A list of roots can't show what it leaves out. The CA10J list left out 14 proof modules.

**A file for each step.** Threads that land side by side then don't conflict. Rejected: one sorted file, as for the Lean inventory, which needs a regeneration at each landing.

**A reason in `changes/` for any weaker line.** Rejected: letting the changed line speak for itself, since a demotion is then one word in a long diff.

**All roots in one run of Agda.** One run takes 9 minutes for 84 roots. Rejected: a run for each root, which would check the shared modules again each time.

**The synthetic module over the roots is never judged.** It isn't part of the study. It takes the library file's options, and was first reported when those were lenient.

**"No verdict" outranks a violation.** The findings are still printed.

**The demand probe counts entries with GHC's coverage.** Rejected: a trace in the program, which would change what is measured.

## Left open

- Whether to enable the part: with the coordinator, after the roots of CA11 have landed.
- The time on GitHub's machines.
