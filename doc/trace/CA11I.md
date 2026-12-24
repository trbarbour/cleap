# Step CA11I: the memory comparison repaired (24 December)

Source: `doc/TASK-AGDA-AFTER-474.md`, CA11I (PRs 475 and 481), and `doc/REVIEW-AGDA-THROUGH-474.md`, section 3. Report `doc/reports/REPORT-CA11I.md`. Code in `agda/ca11i/`. No Agda module is added. Shared modules, `agda/scripts/`, earlier reports and measurements, CI and the pin are unchanged.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| Reproduce CA8's measurement on clean copies | `recorded/ca8-script.txt` | The unchanged script, which copies the sources itself |
| Vary the launcher's footprint and the child's allocation independently | `launch.c` (ballast kept or given back, `fork` or `spawn`), `child.c` | `run.sh floor`: the rule holds for all 126 runs, or it fails |
| A minimal executable, an empty request and one nontrivial request on three clients | `run.sh floor` | The same |
| Does a floor explain the old observations? | Report, sections 1 and 2 | The two old scripts' own peaks, in `recorded/floor.txt` |
| Tell effects of fork and exec from the running client's memory | `Process.exact`, `at most` | `run.sh selftest`; `child.c` reports its own peak |
| Units, scope, sampling bias | Report, section 3; `run.sh sampling` | `recorded/sampling.csv` |
| Separately labelled fields | `Process`, `Heap`; the columns of the raw files | Types; `run.sh one` |
| Build apart from run, ordinary apart from frequent collections | The `phase` column of `clients.csv` | |
| Outputs and failures, a killed child | `finished`, the only way from a run to a figure | `run.sh selftest`; two limits put on a real client in `clients` |
| CA10J's harness on an identical executable | `run.sh compare` | It reports any difference in allocation, held or live memory |
| Correction to CA8 §6 and `measure.py`, old data kept | `proposed/*.patch` | `run.sh proposed`; `recorded/patched-script.txt` |
| What survives without the original run | Report, section 7 | |
| No timing thresholds in CI | Nothing runs this in CI | |

## Decisions, and what was rejected

**A launcher in C**, and not a Python script that forks. Python's own 14 MiB would hide every small program. The launcher also states its own peak, so a reader can tell a figure from a bound without trusting that it is small.

**`max(launcher, program)` is reported as a bound, and never corrected.** Subtracting the launcher's peak would be wrong, as the two aren't added.

**Polling `/proc` was rejected.** It misses short peaks. The kernel's mark at the end misses none.

**A stopped run is another type than a finished one.** A figure can't be taken from it by oversight.

**CA10J's options for frequent collections are kept in `compare`**, so that the harnesses are compared like for like. The closer ones are this step's own.

**The earlier steps' statements are listed, and not patched.** The brief asks for a correction to CA8 alone.

## Left open

Applying the two patches, `-F0.01` in the scripts of CA10C, CA10F and CA10J, and the two statements of CA10D and CA10J, all for the joint step.
