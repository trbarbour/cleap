# CAF15: a better schedule for the study jobs?

27 December 2026 · Base `6e98e1c3dd945540de99df884d82dddcf21c889b` (PR 1021) · Brief: CAF15 in `doc/TASK-AGDA-CA28.md` ([PR 1037](https://github.com/trbarbour/cleap/pull/1037)) · [Trace](../trace/CAF15.md) · Everything is under [`agda/caf15/`](../../agda/caf15/)

## 1. Results

The study jobs of the Agda check share the directories of the study. Today the directories go to the jobs **in turn**, in the order of their names. I compared this offline with a **balanced** dealing: the longest directory first, by estimate, each to the job that is ready soonest, with a penalty for large ones in the same job. A job can also start its groups in today's order, or the longest first.

The slowest job in seconds, if the estimates were right:

| Dealing | Order within a job | Three jobs | Five jobs |
| --- | --- | ---: | ---: |
| In turn | Today's | 935 | 760 |
| In turn | Longest first | 875 | 696 |
| Balanced | Today's | 922 | 718 |
| Balanced | Longest first | 864 | 666 |
| No schedule can be faster than | | 850 | 650 |

1. **I recommend no change.** No schedule can save more than 85 seconds with three jobs or 110 with five, by these estimates. Later times from GitHub leave most of that out of reach (section 3).
2. **The order within a job matters more than the dealing.** Longest first saves about 60 seconds without moving a file to another job. Balancing alone saves 13 with three jobs and 42 with five. But the long groups are often the large ones, so longest first needs more memory at one moment: 8.8 instead of 6.7 GB with three jobs, 9.4 instead of 8.5 GB with five.
3. **Balancing helps with memory, if that is ever needed.** With five jobs the bound for any order falls from 10.5 to 7.8 GB. With three jobs it stays at 9.7 GB, or falls to 8.2 GB with a larger penalty. These are lower bounds, since the memory of 37 of 183 groups is unknown.
4. **More jobs help more than a better schedule.** Five instead of three save 175 seconds in today's way and cost 747 seconds more machine time for each run.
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
- **Groups without a time.** 37 groups are new or changed since CAF12. Each gets the median of the others, 27 seconds, and its memory stays unknown.
- **Cancelled and missing runs** give no figure. The median is taken over the runs that finished.
- **The penalty** is 10 seconds for each GB in a job's bound. [`compare.txt`](../../agda/caf15/recorded/compare.txt) also has 0, 30 and 100.
- **Checks:** 28 of 28 small cases ([`rules.txt`](../../agda/caf15/recorded/rules.txt)). Ten faults put into copies are all noticed ([`mutants.txt`](../../agda/caf15/recorded/mutants.txt)).

The seconds are lower than GitHub's, because the estimate of the 37 groups is low and its machines are often slower. Only the comparison counts.

## 3. If the estimates are wrong

**Synthetic draws.** I multiplied each estimate by one of the 55 measured errors, 200 times. The slowest job, median and the value that a tenth of the draws exceed:

| Dealing | Order | Three jobs | Five jobs |
| --- | --- | ---: | ---: |
| In turn | Today's | 929, 975 | 756, 805 |
| In turn | Longest first | 870, 893 | 688, 718 |
| Balanced | Today's | 926, 962 | 723, 756 |
| Balanced | Longest first | 863, 890 | 670, 687 |

**A look at later times.** CAF14 has read group times from GitHub's logs ([PR 1018](https://github.com/trbarbour/cleap/pull/1018)). It hasn't landed, so it is no input here. I only tried the finished schedules on its times, for the 175 groups that it covers:

| Dealing | Order | Three jobs | Five jobs |
| --- | --- | ---: | ---: |
| In turn | Today's | 1,176 | 838 |
| In turn | Longest first | 1,161 | 788 |
| Balanced | Today's | 1,178 | 808 |
| Balanced | Longest first | 1,145 | 809 |
| No schedule can be faster than | | 1,080 | 762 |

So the gain on these times is at most 31 seconds with three jobs and 50 with five. The logs can be read in several ways, and by one of them today's way is the fastest. GitHub's machines alone change a job's time by about 20%. The draws were too kind because they treat the errors as independent, but the groups without a record took 2.4 times their estimate at the median and the others 1.6 times.

## 4. If the study changes

The slowest job in seconds, five jobs. The files are those that change their job:

| Change (183 or 184 cases each) | In turn, today's order | Balanced, longest first |
| --- | ---: | ---: |
| One new directory without records, at each place (synthetic) | 706 to 763, median 756 | 667 |
| Files that change their job | 0 to 1,705, median 727 | 594 to 900, median 885 |
| One directory of 600 s and 6 GB, known as such (synthetic) | 950 to 1,237, median 1,045 | 950 |
| The same, but nobody knows it yet (synthetic) | 950 to 1,237, median 1,045 | 1,113 to 1,178, median 1,139 |
| The records of one directory are lost | 760 | 663 to 693, median 666 |

- **An unknown slow directory** is where longest first loses, by about 90 seconds at the median. It is taken for a typical one and starts too late. Its worst case is still better.
- **Neither way is stable.** Balancing also moves files when only an estimate changes: up to 1,450 when one directory's records are lost. That costs nothing today, since no result is kept between runs.

## 5. When to look again

- **If memory becomes scarce,** the balanced dealing with five jobs is the first thing to try.
- **If results are ever kept between runs,** neither way fits. CAF6's rule, by a hash of the name, moves nothing.
- **If times are ever at hand without a table to maintain,** longest first is the smallest change: it needs no other dealing.
