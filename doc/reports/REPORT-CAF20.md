# CAF20: eight study jobs, and why the longest got no shorter

29 December 2026 · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` (PR 1375) · Brief: CAF20 in [`doc/TASK-AGDA-CA33.md`](https://github.com/trbarbour/cleap/pull/1378) · [Trace](../trace/CAF20.md) · Everything is under [`agda/caf20/`](../../agda/caf20/)

## 1. Results

The Agda study runs in eight CI jobs since [PR 1350](https://github.com/trbarbour/cleap/pull/1350), which landed on 28 December at 18:53 UTC. 12 runs with eight jobs are complete, on 2,682 to 2,804 files. None was cancelled, failed or started again.

1. **The longest study job is no shorter than with seven.** Its median is 1,281 seconds and the most 1,523, of 1,800 allowed. CAF19 had 1,243 and 1,408 with seven jobs and fewer files.
2. **The cause is how the directories are dealt, not the machines.** `studies7` gets 3,225 seconds of work, brought to one kind of machine. The other seven get 2,267 to 2,777. On equal machines it would have been the longest job in all 12 runs.
3. **Eight is an unlucky number here.** The script deals the directories in turn, by name. Each of the last eight rounds added 20 directories, A to T. With eight jobs the same letter always goes to one of only two jobs. `studies3` and `studies7` get A, E, I, M and Q of every round, and Q is the costliest letter. With seven or nine jobs a letter goes round all of them.
4. **So the eighth job brought far less than I said when I recommended it.** I had assumed that the work gets shared evenly. On today's study it shortens the ordinary longest job by about 90 seconds and the slowest tenth by 30.
5. **Nine jobs would bring what eight should have.** By the replay the longest job then takes 1,169 seconds at the median instead of 1,287, and 1,252 instead of 1,454 in nine tenths of the runs. No other way to deal makes eight jobs as good (section 4).

**I recommend a ninth study job, dealt in turn as now, as a change of its own.** It costs about 270 seconds of machine time for each run with Agda changes. Ten jobs would gain only 40 seconds more, since every letter would then go to a single job. This step changes no workflow.

**The next look.** With eight jobs as they are: at 3,000 files, or when a study job passes 1,600 seconds. With nine: at 3,250 files, or at the same 1,600 seconds.

## 2. The times apart

Seconds. "Seven, later" are the 26 runs with seven jobs after CAF19's records, without the run of section 5. 95% limits in brackets.

| Median | Seven, CAF19's (42 runs) | Seven, later (26) | Eight (12) |
| --- | ---: | ---: | ---: |
| Longest study job | 1,243 (1,223 to 1,276) | 1,346 (1,262 to 1,388) | 1,281 (1,196 to 1,441) |
| The same on equal machines | 983 (960 to 993) | 1,053 (1,041 to 1,089) | 1,094 (1,075 to 1,116) |
| Longest wait of an Agda job for a machine | 21 (18 to 42) | 21 (19 to 88) | 18 (13 to 158) |
| Longest checkout and download of the toolchain | 41 (40 to 42) | 41 (40 to 43) | 41 (40 to 43) |
| Whole run, to its verdict | 1,321 (1,296 to 1,355) | 1,430 (1,359 to 1,472) | 1,393 (1,322 to 1,473) |
| Machine time of the Agda jobs | 10,080 (9,933 to 10,324) | 10,824 (10,471 to 11,097) | 11,708 (10,921 to 12,282) |
| Machine time of all jobs | 10,241 (10,078 to 10,421) | 10,935 (10,561 to 11,195) | 12,222 (11,391 to 12,491) |

- **Queue and downloads are not the cause.** Neither differs between the three samples at the median.
- **"Equal machines"** brings each job to a machine that needs 200 seconds for the sources, which every study job checks first. There the longest job with eight is 41 seconds longer than with seven just before (12 to 67).
- **A share of `agda-roots` decided when 6 of the 12 runs ended.** So a shorter study job shortens only some of the runs.
- **Twelve runs are few.** They give no upper limit for the slowest tenth, for which 36 are needed. That none was stopped shows only that fewer than 22% of such runs are, with 95% certainty. The finding of point 2 doesn't rest on this: it is the same in each of the 12.

## 3. What happened to the longest job

The logs of the 96 study jobs say when each took up which directory. From that I estimated the time of each of the 322 directories, and replayed the script's dealing with CAF14's model. Seconds until all directories of the longest job are done, on equal machines:

| | Longest | Mean of the jobs | Longest over mean |
| --- | ---: | ---: | ---: |
| CAF19's study, seven jobs | 753 | 706 | 1.07 |
| CAF19's study, eight jobs | 782 | 625 | 1.25 |
| The study now, seven jobs | 819 | 769 | 1.07 |
| The study now, eight jobs | 824 | 675 | 1.22 |

The eighth job took 12% off the mean, and the dealing put it back on the longest. Growth added the rest: 155 files in 20 directories.

**How far the model can be trusted.** A recorded job took 0.90 to 1.14 times what the model says from the other runs. For the runs with seven jobs, which it hasn't seen, that is 0.84 to 1.17. When a log leaves open which directory ended, the readings differ: the longest job is 688 to 854 seconds, and with one extreme reading of four eight jobs are clearly better than seven. The recorded jobs don't bear that reading out: `studies7` needs 848 seconds.

**Files say nothing about time.** The seconds of a directory don't go with its number of files (correlation −0.09) or its bytes (0.09). A directory checks again what it imports from others. With the bytes of all those modules the correlation is 0.66.

## 4. More jobs, or another way to deal

Everything here is replayed on today's study and on larger ones. New directories get the names that come next, CA33A and so on, and cost as much as those of the last round. Each job then meets one of the 1,375 recorded machines and one of the model's recorded errors.

**More jobs, dealt in turn as now:**

| Files | Jobs | Longest job, median | Nine tenths | Runs with a job at the limit |
| ---: | ---: | ---: | ---: | ---: |
| 2,804 | 7 | 1,378 | 1,484 | 0.4% |
| | 8 | 1,287 | 1,454 | 0.1% |
| | 9 | 1,169 | 1,252 | 0.0% |
| 3,068 | 8 | 1,428 | 1,606 | 0.7% |
| | 9 | 1,296 | 1,391 | 0.1% |
| 3,246 | 8 | 1,523 | 1,719 | 3.0% |
| | 9 | 1,384 | 1,484 | 0.4% |

Eight stays unlucky. While 57 directories are added one by one, its longest job stays 1.19 to 1.26 times the mean, and it is always `studies7`. With nine it is 1.04 to 1.10, and the longest changes 14 times. These shares are estimates. The records have two jobs of 1,700 seconds and more among 1,375, both with seven jobs.

**Another way to deal, at 2,804 files.** Longest over mean says how evenly the work is shared. The last column has the same when the study's eight full rounds are cut to 10, 11 and so on up to 20 directories, since a rule that suits twenty may not suit another size.

| Jobs | Dealt | Median | Nine tenths | Longest over mean | Rounds of 10 to 20: mean, most |
| ---: | --- | ---: | ---: | ---: | ---: |
| 8 | in turn, as now | 1,287 | 1,454 | 1.22 | 1.16, 1.24 |
| 8 | in turn, each pass one job later | 1,282 | 1,411 | 1.15 | 1.11, 1.15 |
| 8 | in turn, there and back | 1,297 | 1,436 | 1.18 | 1.18, 1.27 |
| 8 | by a hash of the name | 1,264 | 1,358 | 1.06 | 1.06, 1.11 |
| 8 | by bytes | 1,272 | 1,382 | 1.10 | 1.14, 1.23 |
| 8 | by bytes with all imports | 1,273 | 1,376 | 1.08 | 1.09, 1.16 |
| 8 | by recorded times, from a file | 1,263 | 1,352 | 1.05 | 1.05, 1.10 |
| 8 | by the true times, which nobody has | 1,259 | 1,348 | 1.04 | 1.04, 1.07 |
| 9 | **in turn, as now** | **1,169** | **1,252** | **1.05** | **1.09, 1.15** |
| 9 | in turn, each pass one job later | 1,203 | 1,316 | 1.15 | 1.12, 1.20 |
| 9 | in turn, there and back | 1,176 | 1,262 | 1.07 | 1.11, 1.16 |
| 9 | by a hash of the name | 1,253 | 1,360 | 1.18 | 1.24, 1.33 |
| 9 | by bytes with all imports | 1,180 | 1,290 | 1.14 | 1.14, 1.18 |
| 9 | by recorded times, from a file | 1,180 | 1,265 | 1.07 | 1.05, 1.10 |

- **No dealing makes eight jobs as good as nine.** The coordinator asked for eight jobs with a better dealing if that comes within about 5% of nine. Even with the true times, the longest of eight is 7.7% longer, at the median and in nine tenths of the runs, and 7.7% and 7.2% at 2,959 files. The best that needs no file, the hash, is 8.1% and 8.5% longer, and 7.3% and 6.9%.
- **With nine jobs none of the others that need no file is sturdier than in turn.** Over the eleven sizes of rounds, in turn has the lowest mean and the lowest worst case of them. Only recorded times are better, and they need a file that somebody keeps up to date.
- **The hash is good with eight jobs by luck of its kind.** The CRC of names that differ in a few letters spreads them evenly over a power of two. With nine jobs it is the worst, 1.13 to 1.62 with five other salts and without.
- **The fault can return with nine** if rounds get 9 or 18 directories. Cut to 18, the longest is 1.13 times the mean, not 1.22, so that costs less than eight jobs cost now.
- **A changed assignment costs no reuse.** The Agda jobs keep no cache, so every run checks all files again wherever they are.

## 5. The run with 1,700 seconds

Run 52337577446 landed three changes with seven jobs. Its `studies6` had 366 files, few for that day. Its machine needed 366 seconds for the sources, the most of all recorded jobs, where 219 is the median. On equal machines that job would have been among the shorter ones of its run: 944 seconds, against 1,081 for the longest. So this was the machine alone, and is another thing than `studies7` with eight jobs, which is slow on every machine.

**A second one came half an hour later** and hadn't been noticed: run 52343184499, of one change, with 1,715 seconds in `studies3` on a machine of 324. It is in the sample "seven, later".

## 6. One landing: wall time and active time

The landing of PRs 1363 and 1365 had eight jobs. Integration log 3.27 gives 39 minutes from its forming, and I44 found that the landing program's machine slept meanwhile. From the start of its run:

| | Seconds |
| --- | ---: |
| Until the verdict | 1,407 |
| Until it landed, wall time | 2,311 |
| Of this idle, by [I44](../trace/I44.md) | 769 |
| Active | 1,542 |

What a user waited is the wall time. What the check costs the queue is the active time, and 91% of that is the run itself. Its machine time was 12,496 seconds, counted once, beside 22,364 for the two changes' own runs.

## 7. How it was measured

CAF17's `collect.sh` fetched the CI runs from 14:50 UTC on 28 December, where CAF19's records end, to 00:20 on 29 December. [`lines.sh`](../../agda/caf20/lines.sh) fetched the lines about directories from the logs of the runs with eight jobs. [`share.py`](../../agda/caf20/share.py) uses the landed functions of CAF14 and CAF16 to CAF19. In all runs the files of the study jobs add up to those of the tested tree. All requests only read. No workflow was changed, started or run again.

```
agda/caf17/collect.sh 2026-12-28T14:50:00Z 2026-12-29T00:20:00Z /tmp/caf20
agda/caf20/lines.sh /tmp/caf20 /tmp/caf20-lines
jq -r .head_sha /tmp/caf20/runs.jsonl | sort -u | xargs git fetch origin main
python3 agda/caf20/share.py read /tmp/caf20 /tmp/caf20-lines
python3 agda/caf20/share.py why
```

| Command | Result |
| --- | --- |
| `rules`: small made-up cases | [30 of 30](../../agda/caf20/recorded/rules.txt) |
| `runs`: sections 1 and 5 | [`runs.txt`](../../agda/caf20/recorded/runs.txt) |
| `times`: section 2, with the slowest tenth and the differences | [`times.txt`](../../agda/caf20/recorded/times.txt) |
| `why`: section 1, points 2 and 3, and section 3 | [`why.txt`](../../agda/caf20/recorded/why.txt) |
| `deals`: section 4, more jobs | [`deals.txt`](../../agda/caf20/recorded/deals.txt) |
| `sturdy`: section 4, other ways to deal | [`sturdy.txt`](../../agda/caf20/recorded/sturdy.txt) |
| `group`: section 6 | [`group.txt`](../../agda/caf20/recorded/group.txt) |

Twenty-one faults put into copies of the script are all noticed ([`mutants.txt`](../../agda/caf20/recorded/mutants.txt)).

## 8. What is missing

- **Nine jobs** are replayed and not run. The change's own run will show the first times.
- **Memory** of nine jobs isn't looked at here. With fewer directories for each job, four large ones meet less often, but that depends on the dealing and belongs to the change.
- **More runs.** All 12 come from four hours of one evening.
- **`agda-roots`** gets no help from more study jobs. Its longest share is now as long as the study jobs in half of the runs.
