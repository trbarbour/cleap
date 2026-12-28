# CAF19: seven study jobs, and the room that is left

28 December 2026 · Base `be9e3a710e05983cd126d2d6187236abf04083e6` (PR 1312) · Brief: CAF19 in [`doc/TASK-AGDA-CA32.md`](https://github.com/trbarbour/cleap/pull/1315) · [Trace](../trace/CAF19.md) · Everything is under [`agda/caf19/`](../../agda/caf19/)

## 1. Results

The Agda study runs in seven CI jobs since [PR 1262](https://github.com/trbarbour/cleap/pull/1262), which landed on 28 December at 04:08 UTC. 42 runs with seven jobs are complete, from 03:44 (the change's own run) to 10:56 UTC, on 2,496 to 2,649 files.

1. **CAF18's estimate held where it matters.** [CAF18](REPORT-CAF18.md) said, before any such run, how long the longest job would be. In nine tenths of the runs it said at most 1,339 seconds, and it was 1,336. 3 of the 42 runs were longer than it says for their size, where 4 are expected.
2. **The ordinary run is a little slower than it said.** 33 of 42 runs were above its median, where 21 are expected. The difference is about 23 seconds.
3. **Nothing went wrong.** No study job of 294 was cancelled, failed or was stopped at the limit, and no run was started again. The longest took 1,408 of 1,800 seconds.
4. **The room lasts to about 3,200 files.** With what is known now, 1% of the runs would have a job at the limit at 3,000 and 3,100 files, 3% at 3,200 and 9% at 3,300 (section 3). `main` has 2,649.
5. **`agda-roots` is no danger yet.** Its two jobs grow by 0.18 seconds for each file, the study jobs by 0.47. They decided when 9 of the 42 runs ended. Their longest took 1,306 seconds here, and 1,485 in CAF18's runs.

> **Corrected the same afternoon: don't wait, the eighth job comes now.** At 16:31 UTC a landing got a machine slower than any recorded here, and a study job took 1,700 of the 1,800 seconds. With that run and ten others since, 1% of the runs with seven jobs would have a job at the limit at 2,900 files and 2% at 3,000. With eight jobs it is none at either. The reasons and numbers are in [CAF6's trace](../trace/CAF6.md#eight-study-jobs-28-december-a-change-of-its-own). The rest of this report is as it was written, on its 42 runs.

**I recommend no change now.** The next look is due at 3,000 files, and an eighth study job before 3,200. By the same estimate it moves the point where runs start to be stopped by 200 to 300 files. This step changes no workflow.

**Which count?** 2,649 is CAF17's count, the files that the study jobs share, and all sizes here are in it. All Agda files under `agda/clients` and `agda/test/refused` are 2,727. The other 78 belong to the jobs `modules` and `clients`.

## 2. The times apart

All 42 runs with seven study jobs. Seconds, with 95% limits in brackets:

| | Median | Nine tenths | Most |
| --- | ---: | ---: | ---: |
| Longest wait of an Agda job for a machine | 21 (18 to 42) | 177 (102 to 307) | 307 |
| Waiting on the path that decided the end | 29 (22 to 32) | 136 (68 to 287) | 287 |
| Longest study job | 1,243 (1,223 to 1,276) | 1,336 (1,308 to 1,408) | 1,408 |
| The Agda job that decided the end | 1,241 (1,227 to 1,276) | 1,336 (1,303 to 1,408) | 1,408 |
| Whole run, to its verdict | 1,321 (1,296 to 1,355) | 1,413 (1,384 to 1,511) | 1,511 |
| Machine time of all Agda jobs | 10,080 (9,933 to 10,324) | 10,972 (10,521 to 11,430) | 11,430 |

**Seven jobs against six at like size,** within 25 files of a run of the other kind: 7 runs with six, 15 with seven.

| Median | Six | Seven | Seven minus six |
| --- | ---: | ---: | ---: |
| Longest study job | 1,335 | 1,223 | −112 (−171 to −60) |
| Whole run | 1,370 | 1,293 | −77 (−176 to +37) |
| Longest wait for a machine | 18 | 83 | +65 (0 to +95) |
| Machine time of all Agda jobs | 9,334 | 9,921 | +587 (−288 to +1,136) |

The seventh job shortens the longest study job. That the whole run gets shorter is likely and not certain: some of the gain goes into waiting. The waits may come from the hour, 04:00 to 06:00 UTC, when many changes ran at once, and not from the seventh job.

**The matched sample is still too small for a tail.** At most 20 of the 42 runs lie within 25 files of one size, and 36 are needed. The limits for nine tenths above are those of all 42 runs, over 153 files.

## 3. Room below the limit

The method is CAF18's: a line for each kind of job, and how far each single job was from it. Runs with six study jobs are used too, with their work redealt to seven and the setup paid by each. That gives 108 runs with 690 study jobs and 216 jobs of `agda-roots`.

| Files | Longest job, nine tenths | Runs with a job at the limit | 95% limits | The same with eight study jobs |
| ---: | ---: | ---: | ---: | ---: |
| 2,649 | 1,382 | 0% | | 0% |
| 2,900 | 1,539 | 0% | 0% to 1% | 0% |
| 3,000 | 1,602 | 1% | 0% to 3% | 0% (0% to 1%) |
| 3,100 | 1,664 | 1% | 0% to 5% | 0% (0% to 2%) |
| 3,200 | 1,726 | 3% | 0% to 12% | 0% (0% to 3%) |
| 3,300 | 1,779 | 9% | 2% to 29% | 1% (0% to 5%) |
| 3,400 | 1,841 | 20% | 5% to 58% | 1% (0% to 7%) |

- **0% means** that no job of the records would reach the limit at that size, however unlucky. A worse one is possible. From the 42 runs alone, without any estimate, fewer than 6.9% of such runs are stopped, with 95% certainty.
- **The 42 runs alone** give the same picture, less sure: no run at the limit up to 3,300 files, but with limits up to 13% at 3,000. They cover too few sizes to show the growth.
- **`agda-roots`** adds nothing to these shares up to 3,400 files. More study jobs don't help it, so it is the next thing to look at if the study keeps growing.
- **The pace.** `main` went from 2,496 to 2,649 files between 04:08 and 10:34 UTC, 24 an hour. 3,000 files are about 15 such hours away.

## 4. One landing, every run once

Section 3.26 of the integration log lists the group of PRs 1269, 1270 and 1278, formed at 05:42 UTC, landed after 24 minutes with one run. In the records its run began at 05:44 and had its verdict after 1,305 seconds, which is 22 of those 24 minutes. Machine time of the CI runs, in seconds:

| | Runs | Machine time |
| --- | ---: | ---: |
| The changes' own last runs. The log's "runner minutes on the change's own last run" counts these | 3 | 30,579 |
| An earlier run of one of them | 1 | 9,311 |
| The group's run, once. The log's figure leaves it out | 1 | 10,078 |
| Together | 5 | 49,968 |
| If the group's run were charged to each of the three changes | | 70,124 |

`main`'s own run after the landing belongs to no change and isn't in the table. The other four landings of several Agda changes are in [`group.txt`](../../agda/caf19/recorded/group.txt).

## 5. How it was measured

CAF17's `collect.sh` fetched the 91 CI runs from 03:30 to 14:50 UTC on 28 December. Two weren't finished and aren't used. 45 have study jobs, 42 of them seven and 3 six. They are read together with the records of CAF17 and CAF18, which end where these begin, and a run in two of them would be refused. In all 45 the files of the study jobs add up to the study's files in the tested tree. [`margin.py`](../../agda/caf19/margin.py) uses the landed functions of CAF16 to CAF18. All requests only read. No workflow was changed, started or run again.

```
agda/caf17/collect.sh 2026-12-28T03:30:00Z 2026-12-29T14:00:00Z /tmp/caf19
jq -r .head_sha /tmp/caf19/runs.jsonl | sort -u | xargs git fetch origin main
python3 agda/caf19/margin.py read /tmp/caf19
python3 agda/caf19/margin.py room
```

| Command | Result |
| --- | --- |
| `rules`: small made-up cases | [14 of 14](../../agda/caf19/recorded/rules.txt) |
| `runs`: section 1, points 3 and 5, and the matched sample | [`runs.txt`](../../agda/caf19/recorded/runs.txt) |
| `times`: section 2 | [`times.txt`](../../agda/caf19/recorded/times.txt) |
| `room`: section 1, points 1, 2 and 4, and section 3 | [`room.txt`](../../agda/caf19/recorded/room.txt) |
| `group`: section 4 | [`group.txt`](../../agda/caf19/recorded/group.txt) |

Twelve faults put into copies of the script are all noticed ([`mutants.txt`](../../agda/caf19/recorded/mutants.txt)).

## 6. What is missing

- **Larger studies.** Everything above 2,649 files is extrapolation. New studies can cost more or less than old ones for each file.
- **Eight jobs** are not measured. But the same kind of estimate held for seven.
- **Independent runs.** A landing and the run of `main` after it check the same files, and all 42 runs come from seven hours of one day.
