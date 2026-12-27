# CAF15: a better schedule for the study jobs?

27 December 2026 · Base `6e98e1c3dd945540de99df884d82dddcf21c889b` (PR 1021) · Brief: CAF15 in `doc/TASK-AGDA-CA28.md` ([PR 1037](https://github.com/trbarbour/cleap/pull/1037)) · [Trace](../trace/CAF15.md) · Everything is under [`agda/caf15/`](../../agda/caf15/)

## 1. Results

The study jobs of the Agda check share the directories of the study. Today the directories go to the jobs **in turn**, in the order of their names. I compared this offline with a **balanced** dealing: the longest directory first, by estimate, each to the job that is ready soonest, with a penalty for large ones in the same job. A job can also start its groups in today's order, or the longest first.

The slowest job in seconds, if the estimates were right:

| Dealing | Order within a job | Three jobs | Five jobs |
| --- | --- | ---: | ---: |
| In turn | Today's | 931 | 749 |
| In turn | Longest first | 869 | 689 |
| Balanced | Today's | 911 | 714 |
| Balanced | Longest first | 852 | 662 |
| No schedule can be faster than | | 840 | 644 |

1. **I recommend no change.** No schedule can save more than 91 seconds with three jobs or 105 with five, by these estimates. Later times from GitHub leave most of that out of reach (section 3).
2. **The order within a job matters more than the dealing.** Longest first saves about 60 seconds without moving a file to another job. Balancing alone saves 20 with three jobs and 35 with five. But the long groups are often the large ones, so longest first needs more memory at one moment: 8.8 instead of 6.7 GB with three jobs, 9.4 instead of 7.6 GB with five.
3. **Balancing helps with memory, if that is ever needed.** With five jobs the bound for any order falls from 10.5 to 7.1 GB. With three jobs it falls from 9.5 to 9.0 GB, or to 7.9 GB with a larger penalty. These are lower bounds, since the memory of 44 of 183 groups is unknown.
4. **More jobs help more than a better schedule, if machines are free.** Five instead of three save 182 seconds in today's way and cost 750 seconds more machine time for each run. When several runs compete for machines, the waiting can be longer than that (section 3).
5. **Every way checks each file exactly once:** 1,705 files in 183 groups. The files beside the directories belong to the job `modules` and aren't dealt.

A balanced dealing would also need a table of times in the repository that somebody keeps up to date. Today's way needs only the names.

## 2. How it works

[`sched.py`](../../agda/caf15/sched.py) finds files, groups and imports with CAF6's functions. It uses only records that have landed.

| What | From |
| --- | --- |
| Seconds and memory of each module | CAF12, `whole.tsv`, at `a5558f9c` |
| Seconds of 55 whole groups, to fit the estimate | CAF6, `cost.tsv`, at `597b1c5f` |
| Setup of a job, 350 seconds | A minute for the toolchain (`doc/trace/CA0.md`), 290 seconds for the sources (CAF6, `times.txt`) |

- **The estimate** of a group is 1.18 times the seconds of its own modules, 0.13 times those of other groups' modules that it checks again, and 0.73 seconds for each file. The factors are a least-squares fit.
- **How good it is.** For the 55 groups the measured time is 0.30 to 1.57 times the estimate, with a median of 1.01 ([`estimate.txt`](../../agda/caf15/recorded/estimate.txt)).
- **Groups without a time.** 44 groups contain modules that are new or changed since CAF12, or check such modules of another group again. One unknown module makes the whole group unknown. Each of these groups gets the median of the others, 27 seconds, and its memory stays unknown.
- **Cancelled and missing runs** give no figure. The median is taken over the runs that finished.
- **The penalty** is 10 seconds for each GB in a job's bound. [`compare.txt`](../../agda/caf15/recorded/compare.txt) also has 0, 30 and 100.
- **Checks:** 30 of 30 small cases ([`rules.txt`](../../agda/caf15/recorded/rules.txt)). Eleven faults put into copies are all noticed ([`mutants.txt`](../../agda/caf15/recorded/mutants.txt)).

The seconds are lower than GitHub's, because the estimate of the 44 groups is low and its machines are often slower. Only the comparison counts.

## 3. If the estimates are wrong

**Synthetic draws.** I multiplied each estimate by one of the 55 measured errors, 200 times. The slowest job, median and the value that a tenth of the draws exceed:

| Dealing | Order | Three jobs | Five jobs |
| --- | --- | ---: | ---: |
| In turn | Today's | 922, 968 | 751, 797 |
| In turn | Longest first | 861, 885 | 682, 711 |
| Balanced | Today's | 910, 953 | 714, 758 |
| Balanced | Longest first | 852, 875 | 664, 681 |

**A look at later times.** CAF14 has read group times from GitHub's logs ([PR 1018](https://github.com/trbarbour/cleap/pull/1018)). It hasn't landed, so it is no input here. I only tried the finished schedules on its times, for the 175 groups that it covers:

| Dealing | Order | Three jobs | Five jobs |
| --- | --- | ---: | ---: |
| In turn | Today's | 1,176 | 838 |
| In turn | Longest first | 1,161 | 787 |
| Balanced | Today's | 1,139 | 834 |
| Balanced | Longest first | 1,116 | 805 |
| No schedule can be faster than | | 1,080 | 762 |

So the gain on these times is at most 60 seconds with three jobs and 51 with five. The logs can be read in several ways, and by one of them today's way is the fastest with five jobs. GitHub's machines alone change a job's time by about 20%. The draws were too kind because they treat the errors as independent, but the groups without a record took 3.0 times their estimate at the median and the others 1.6 times.

**Waiting for machines is left out.** Every figure here, and in CAF14, takes a job to start at once. That isn't always so. Since the check has five study jobs, a run starts about 14 jobs. On 27 December, shortly after 06:00 UTC, five or more runs were going at once, and some jobs waited 17 minutes for a machine. That is more than five times the 182 seconds that five jobs save by these estimates, and five jobs make the queue longer, since each run asks for two more machines. How often it happens isn't measured. It doesn't change the comparison between schedules with the same number of jobs.

## 4. If the study changes

The slowest job in seconds, five jobs. The files are those that change their job:

| Change (183 or 184 cases each) | In turn, today's order | Balanced, longest first |
| --- | ---: | ---: |
| One new directory without records, at each place (synthetic) | 699 to 759, median 751 | 662 |
| Files that change their job | 0 to 1,705, median 727 | 594 to 967, median 934 |
| One directory of 600 s and 6 GB, known as such (synthetic) | 950 to 1,231, median 1,043 | 950 |
| The same, but nobody knows it yet (synthetic) | 950 to 1,231, median 1,043 | 1,097 to 1,189, median 1,110 |
| The records of one directory are lost | 749 | 652 to 684, median 662 |

- **An unknown slow directory** is where longest first loses, by about 70 seconds at the median. It is taken for a typical one and starts too late. Its worst case is still better.
- **Neither way is stable.** Balancing also moves files when only an estimate changes: up to 1,496 when one directory's records are lost. That costs nothing today, since no result is kept between runs.

## 5. When to look again

- **If runs often wait for machines,** compare three and five jobs again with the waiting included. Until then, fewer runs at once help more than any schedule.
- **If memory becomes scarce,** the balanced dealing with five jobs is the first thing to try.
- **If results are ever kept between runs,** neither way fits. CAF6's rule, by a hash of the name, moves nothing.
- **If times are ever at hand without a table to maintain,** longest first is the smallest change: it needs no other dealing.
