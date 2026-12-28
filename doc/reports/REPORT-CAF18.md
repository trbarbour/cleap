# CAF18: the slow tail of six study jobs, and the room below the time limit

28 December 2026 · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` (PR 1257) · Brief: CAF18 in [`doc/TASK-AGDA-CA31.md`](https://github.com/trbarbour/cleap/pull/1259) · [Trace](../trace/CAF18.md) · Everything is under [`agda/caf18/`](../../agda/caf18/)

## 1. Results

[CAF17](REPORT-CAF17.md) had 29 runs with six study jobs, too few for the slowest tenth. Now there are 63, from 27 December 14:57 to 28 December 00:53 UTC, on 2,177 to 2,496 files. `main` has 2,496 files by CAF17's count.

1. **The strict test isn't met.** 19 runs at the most lie within 25 files of one size, 17 fewer than the 36 that CAF17 asked for. The study grows too fast for that: about 28 files an hour that evening. So I give the tail in two other ways, below.
2. **The 36 runs of 2,340 to 2,496 files, as they were:** the longest study job took up to 1,363 seconds in nine tenths of them (limits 1,343 to 1,373), and 1,373 at the most.
3. **Nothing went wrong in the 63 runs.** No study job of 378 was cancelled, failed or was stopped, and no run was started again. So with 95% certainty fewer than 4.6% of such runs are stopped by the limit of 1,800 seconds.
4. **The room is enough now and gone at about 3,000 files** (section 3). At 2,900 files about 3% of the runs would have a job at the limit (0% to 14%), at 3,100 about 14% (2% to 55%).
5. **The longest Agda job of all was not a study job.** One share of `agda-roots` took 1,485 seconds. Its limit is 1,800 too. In 16 of the 63 runs a share of `agda-roots` decided when the run ended.

**I recommend no change now, and a decision before the study passes about 2,800 files.** At the pace of that evening those are 11 hours of work away. The natural step is a seventh study job. By the same estimate it moves the point where runs start to be stopped by about 300 files. The coordinator has asked for it as a change of its own. A higher limit would be Tim's to choose. This step changes no workflow.

## 2. The four times apart

Seconds, with 95% limits in brackets. Waiting doesn't depend on the size, so it is over all 63 runs. The rest is over the 36 runs of 2,340 to 2,496 files.

| | Median | Nine tenths | Most |
| --- | ---: | ---: | ---: |
| Longest wait of an Agda job for a machine | 20 (18 to 21) | 46 (27 to 124) | 211 |
| Waiting on the path that decided the end | 23 (21 to 27) | 45 (35 to 72) | 178 |
| Longest study job | 1,280 (1,196 to 1,310) | 1,363 (1,343 to 1,373) | 1,373 |
| The Agda job that decided the end | 1,280 (1,196 to 1,330) | 1,364 (1,345 to 1,485) | 1,485 |
| Whole run, to its verdict | 1,329 (1,299 to 1,370) | 1,399 (1,386 to 1,613) | 1,613 |
| Machine time of all Agda jobs | 9,171 (8,973 to 9,411) | 9,724 (9,485 to 10,302) | 10,302 |

For the tail this is the first real upper limit. CAF17's worry about the waiting, 122 seconds in nine tenths of 13 runs, was the hour: it is 46 over all.

## 3. Room below the limit

One run gives one longest job, which is little to learn a tail from. But it gives eight jobs that could be stopped: six study jobs and two of `agda-roots`. The others take 447 seconds at the most. So I draw a line through the runs' mean job, for each of the two kinds, and note how far each of the 504 jobs was from it, as a share. A run is in time if all of its eight jobs are. That assumes that the jobs of a run get their machines independently.

A check: the longest study job should be above the estimate for nine tenths in 6 of the 63 runs. It is in 6.

| Files | Longest job, nine tenths | Runs with a job at the limit | 95% limits | The same with seven study jobs |
| ---: | ---: | ---: | ---: | ---: |
| 2,496 | 1,460 | 0% | | 0% |
| 2,700 | 1,563 | 0% | 0% to 3% | 0% |
| 2,800 | 1,628 | 2% | 0% to 6% | 0% |
| 2,900 | 1,693 | 3% | 0% to 14% | 0% |
| 3,000 | 1,759 | 6% | 0% to 31% | 0% |
| 3,100 | 1,824 | 14% | 2% to 55% | 2% |
| 3,200 | 1,889 | 28% | 3% to 77% | 4% |

- **0% means** that even a job as unlucky as the worst of the 504 would be in time. A worse one is possible.
- **The simpler way is gloomier and less sure.** A line through the 63 longest jobs alone gives 1,480 seconds for nine tenths at 2,496 files and 1,818 at 2,900 (1,660 to 1,939). Leaving out the runs of `main`, which check a landing's files again, gives 1,502 and 1,878.
- **CAF17 put the worst case at 2,894 files,** from the growth with five jobs. The worst job seen since then agrees with that: it would reach the limit between 2,700 and 2,800 files.
- **All sizes above 2,496 are extrapolation.** New studies can cost more or less than old ones for each file.
- **Seven jobs** are not measured. The estimate shares the same work among seven, and each still pays the setup of 259 seconds.

## 4. One landing, every run once

Section 3.25 of the integration log lists the group of PRs 1204, 1206 and 1208, formed at 21:01 UTC, landed after 24 minutes with one run. In the records its run began at 21:03 and had its verdict after 1,305 seconds, which is 22 of those 24 minutes. Machine time of the CI runs, in seconds:

| | Runs | Machine time |
| --- | ---: | ---: |
| The changes' own last runs. Section 3.25's "runner minutes on the change's own last run" counts these | 3 | 27,330 |
| An earlier run of PR 1204, on the commit before its review | 1 | 8,710 |
| The group's run, once. Section 3.25 says that its median leaves this out | 1 | 9,361 |
| Together | 5 | 45,401 |
| If the group's run were charged to each of the three changes | | 64,123 |

`main`'s own run after the landing checks the same files once more. It belongs to no change and isn't in the table. The other ten landings of several changes with six jobs are in [`group.txt`](../../agda/caf18/recorded/group.txt).

## 5. How it was measured

CAF17's `collect.sh` fetched the 88 CI runs from 20:00 UTC on 27 December to 03:30 on the 28th, all completed. 34 of them have study jobs. They are in [`recorded/`](../../agda/caf18/recorded/) and are read together with CAF17's records, which end before 20:00. A run in both would be refused. In all 34 the files of the study jobs add up to the study's files in the tested tree. [`tail.py`](../../agda/caf18/tail.py) uses the landed functions of CAF16 and CAF17. All requests only read. No workflow was changed, started or run again.

```
agda/caf17/collect.sh 2026-12-27T20:00:00Z 2026-12-28T20:00:00Z /tmp/caf18
jq -r .head_sha /tmp/caf18/runs.jsonl | sort -u | xargs git fetch origin main
python3 agda/caf18/tail.py read /tmp/caf18
python3 agda/caf18/tail.py tail
```

| Command | Result |
| --- | --- |
| `rules`: small made-up cases | [25 of 25](../../agda/caf18/recorded/rules.txt) |
| `runs`: section 1, points 1 and 3 | [`runs.txt`](../../agda/caf18/recorded/runs.txt) |
| `tail`: sections 2 and 3 | [`tail.txt`](../../agda/caf18/recorded/tail.txt) |
| `group`: section 4 | [`group.txt`](../../agda/caf18/recorded/group.txt) |

Seventeen faults put into copies of the script are all noticed ([`mutants.txt`](../../agda/caf18/recorded/mutants.txt)).

## 6. What is missing

- **36 runs within 25 files of one size.** They will exist only if the study stops growing for a while.
- **Independent runs.** A landing and the run of `main` after it check the same files, and all 63 come from ten hours of one day.
- **A run that was stopped.** None exists, so the estimate of the share above the limit can't be compared with one.
