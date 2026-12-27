# CAF14: three or five study jobs, compared offline

27 December 2026 · Base `d4b040b4e08da41f331411834f5893cb8300a5ec` (PR 1005) · Brief: CAF14 in `doc/TASK-AGDA-CA27.md` ([PR 1016](https://github.com/trbarbour/cleap/pull/1016)) · [Trace](../trace/CAF14.md) · Everything is under [`agda/caf14/`](../../agda/caf14/)

## 1. Results

`agda/scripts/check.sh` deals the directories of the Agda study to three jobs. I replayed that dealing at the base, with three jobs and with five, using old records alone: GitHub's logs of eight changes that landed, and CAF12's memory figures. Nothing was run on GitHub.

| | Three jobs | Five jobs |
| --- | ---: | ---: |
| Slowest job | 1,167 s | 833 s |
| All study jobs together | 3,254 s | 3,838 s |
| Largest single process, at least | 3.8 GB | 3.8 GB |
| Groups that run at the same time, at least | 7.8 GB | 9.9 GB |
| The same in any order of the groups, at least | 9.7 GB | 10.5 GB |
| Typical directories that can still be added, on a slow machine, before a job passes 1,800 s | 77 | 281 |

1. **Five jobs save 334 seconds (29%) in the slowest job and cost 584 seconds of machine time (18%) for each run.** The cost is the toolchain and the sources, which each job does again in about 271 seconds. The groups' own work is the same.
2. **Five jobs need no more memory than three, in general.** The bound depends on which large groups meet in one job. Today that is slightly worse with five. With one heavy directory more, it is mostly better with five (section 4).
3. **Neither number protects against the four largest groups in one job.** They would need at least 12.3 GB, or 15.3 GB at 1.24 times the measured memory.
4. **Files change their job equally often with three and with five.** One more directory moves every file after it in the order of the names, whatever the number of jobs. Going from three to five moves 1,287 of 1,644 files. That costs nothing, since no result is kept between runs.
5. **Each file is checked by exactly one job:** 1,714 files with three jobs and with five, by the script's own functions.

**I recommend five jobs**, because of the time limit and not because of memory. The step can be taken back at any time. This step changes no workflow.

## 2. How the comparison works

[`split.py`](../../agda/caf14/split.py) has these commands:

| Command | What it does | Result |
| --- | --- | --- |
| `rules` | Small cases with known answers, and faults that must be refused | [23 of 23](../../agda/caf14/recorded/rules.txt) |
| `landed` | Runs the lines of the checked-in script that deal, unchanged, on the base's list of files. Compares them with the model, and the model with the groups that GitHub's 24 jobs really took, in their order | [33 of 33](../../agda/caf14/recorded/landed.txt) |
| `replay` | Predicts each recorded job from the other runs alone | [0.80 to 1.25 times, median 1.03](../../agda/caf14/recorded/replay.txt) |
| `compare` | The figures of this report | [`compare.txt`](../../agda/caf14/recorded/compare.txt) |

- **Coverage.** `coverage` names each file that is left out, checked twice, or not of the study.
- **Times.** A group's time is its median over the runs in which its files were those of the base. A log shows when each group first and last speaks. A group's refusals come last and say nothing, so its end is the start of the group that took its place.
- **Clock.** A job takes its groups in the order in which bash lists the keys of an array, four at a time.
- **Memory.** One process at a time and several at once are separate figures. The second adds the largest process of each group that runs at the same moment.
- **Unknown.** A cancelled or missing sample is never a zero. The jobs of these eight runs all succeeded, so the rule for a cancelled one is held by a fixture. Memory is unknown for 29 of 175 groups, which are newer than CAF12's measurement, and for all files that must be refused.

Ten faults put into copies of the script are all noticed ([`mutants.txt`](../../agda/caf14/recorded/mutants.txt)).

## 3. How good the times are

**The machine matters more than the dealing.** A recorded job took between 0.80 and 1.25 times what the model says. So one run of each doesn't show which number of jobs is better, and the model does.

**One later run agrees.** [PR 1006](https://github.com/trbarbour/cleap/pull/1006) proposes five jobs and ran them once, on a study with 169 of the 175 groups. That run isn't an input here. For its study the model says 720, 822, 764, 732 and 706 seconds, and it took 650, 819, 759, 687 and 541.

## 4. When the study changes

The slowest job in seconds, and the bound for any order of the groups:

| Change | Cases | Three: slowest | Five: slowest | Three: GB | Five: GB |
| --- | ---: | ---: | ---: | ---: | ---: |
| One typical directory more, at each place (synthetic) | 176 | 1,126 to 1,220 | 780 to 872 | 9.7 to 11.8 | 9.9 to 11.8 |
| One directory less, each in turn | 175 | 1,086 to 1,154 | 791 to 856 | 9.0 to 9.7 | 8.4 to 10.5 |
| One heavy directory of 600 s and 6 GB more, at each place (synthetic) | 176 | 1,137 to 1,698 | 874 to 1,324 | 11.1 to 16.1 | 10.5 to 16.1 |

A typical directory is the median: 44 seconds of work and 9 files. The heavy one is invented, and larger than anything in the study.

- **With the heavy directory** the bound passes 16 GB at 6 of 176 places with three jobs and at 1 with five. At 1.24 times the memory it does so at 107 places and at 34.
- **Growth.** With forty typical directories more, the slowest job takes 1,307 seconds with three jobs and 919 with five.

## 5. If memory varies

| Jobs | As measured | 1.24 times | 1.5 times | Reaches 16 GB at |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 9.7 GB | 12.0 GB | 14.6 GB | 1.65 times |
| 5 | 10.5 GB | 13.0 GB | 15.7 GB | 1.53 times |

- **These are lower bounds.** CAF12 measured each module by itself, under a limit for the heap of 1,850 MB, or 7,850 MB for five that needed it. In a job there is no limit, and a file can need more. The factor 1.24 comes from the review of CAF13. It is an example and not a statistical bound.
- **The unknown groups** change neither bound if each needs 1.7 GB, which nine tenths of the known groups stay below.

## 6. Limits

- The eight runs lie within six hours of one evening. GitHub's machines may differ on other days.
- The waiting time for a machine isn't part of the model.
- A group's memory counts as its peak for as long as it runs, so the figure for groups at the same time is too high for the known groups. For the unknown ones it is too low.
- A group's end in the logs can be wrong by the few seconds of its refusals. The sum over a job is right.
