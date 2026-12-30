# CAF21: nine study jobs observed, and their memory

29 December 2026 · Base `792233c37b65f754441c27bf58c994f6867b4e09` (PR 1437) · Brief: CAF21 in [`doc/TASK-AGDA-CA34.md`](https://github.com/trbarbour/cleap/pull/1439) · [Trace](../trace/CAF21.md) · Everything is under [`agda/caf21/`](../../agda/caf21/)

> **Corrected on 30 December** (section 10). The replays of sections 4, 7 and 8 took the directory CA25Q for 70 seconds, as the logs suggest. It needed about 470. So their figures for eleven jobs were too good. That evening three study jobs also passed 1,600 seconds, and [PR 1496](https://github.com/trbarbour/cleap/pull/1496) proposes eleven jobs with a faster proof in CA25Q. The observed times, section 5 and the memory of section 6 aren't affected.

## 1. Results

The Agda study runs in nine CI jobs since [PR 1380](https://github.com/trbarbour/cleap/pull/1380), which landed on 29 December at 01:09 UTC. 36 runs with nine jobs, on 2,804 to 2,963 files, are the sample of this report. Just before it was sent, 15 more had ended, on 2,970 to 3,032 files. They are in section 8, and in the table below. No run was cancelled, stopped at the limit or started again.

1. **Keep nine. Neither trigger is reached.**

   | | Trigger | In the 36 runs | Gap | With the 15 later runs | Gap |
   | --- | ---: | ---: | ---: | ---: | ---: |
   | Study files | 3,250 | 2,963 | 287 | 3,032 | 218 |
   | Longest study job, seconds | 1,600 | 1,380 | 220 | **1,546** | **54** |

   So no other distribution is proposed here. But the time may reach its trigger before the files do, perhaps in this round. Eleven jobs are the replayed candidate then (section 8).
2. **CAF20's replay held, a little too good at first.** It said 1,169 seconds for the median longest job at 2,804 files, and 1,250 at 2,959. The runs near those sizes had 1,203 and 1,278.
3. **Machines now matter more than the dealing.** With all machines alike, the longest job of the slowest run would have been 1,168 seconds instead of 1,383. With the work shared evenly it would still have been 1,343.
4. **`agda-roots` is now as much the limit as the study jobs.** One of its two shares decided when 19 of the 36 runs ended. Its slowest took 1,475 seconds, more than any study job of these runs. More study jobs don't help it.
5. **Nine jobs fit in memory.** All 342 directories are now measured, on a machine like GitHub's. A job needs at most 12.4 of 16 GB, even if its four largest directories meet. GitHub's own machines still report nothing.

**The next look** stays at 3,250 files or a job of 1,600 seconds. I suggest that the second trigger counts the shares of `agda-roots` too. The most there is 1,475 seconds.

## 2. The times

Seconds, with 95% limits in brackets. The runs with eight jobs are CAF20's 12 and two later ones.

| Median | Eight (14 runs) | Nine (36 runs) |
| --- | ---: | ---: |
| Study files | 2,786 | 2,851 |
| Longest study job | 1,281 (1,196 to 1,441) | 1,228 (1,196 to 1,295) |
| The same on equal machines | 1,103 (1,075 to 1,148) | 974 (944 to 998) |
| Longer share of the roots | 1,129 (995 to 1,303) | 1,220 (1,086 to 1,301) |
| Longest wait of an Agda job for a machine | 18 (13 to 158) | 22 (20 to 73) |
| Longest checkout and download of the toolchain | 41 (40 to 43) | 42 (41 to 43) |
| Whole run, to its verdict | 1,393 (1,312 to 1,473) | 1,372 (1,340 to 1,444) |
| Machine time of the Agda jobs | 11,708 (10,921 to 12,282) | 12,330 (11,930 to 12,638) |
| Machine time of all jobs | 11,994 (11,251 to 12,491) | 12,496 (12,351 to 12,796) |

- **In nine tenths of the runs** the longest study job took at most 1,337 seconds, against 1,473 with eight. The verdict came within 1,522 seconds, the slowest after 1,744.
- **The ninth job shortened the study jobs, not the runs.** On equal machines the longest study job is 129 seconds shorter (91 to 161), on a larger study. The verdict is 21 seconds earlier, which the limits (84 later to 70 earlier) don't tell from nothing. The roots grew meanwhile and decide half of the runs.
- **Queue.** The longest wait of any Agda job was 520 seconds. In nine tenths of the runs it was at most 246.
- **Machine minutes.** All 37 runs with nine jobs took 7,722 minutes, each run counted once: 4,950 for 24 runs of changes, 1,064 for five landings with 19 changes, 1,708 for eight runs of `main`. A run takes about 210.
- **The five landings** had longest study jobs of 1,143, 1,323, 1,220, 1,338 and 1,380 seconds. These are the figures of integration log 3.28.
- **One run is left out**, 52427178057. Its `studies4` failed after 988 seconds because a refused program of CA33B gave another message than expected. That is a finding about the change, not about the jobs.
- **How sure this is.** That none of 36 was stopped shows that fewer than 8% of such runs are, with 95% certainty. At most 22 runs have about the same size, so the slowest tenth at one size has no upper limit.

## 3. Against CAF20's replay

Each run is set beside the closer of the two sizes that CAF20 replayed. Seconds of the longest study job:

| Replayed at | Runs | Their files, median | Median: said | Seen | Nine tenths: said | Seen |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2,804 | 22 | 2,824 | 1,169 | 1,203 (1,143 to 1,285) | 1,252 | 1,322 |
| 2,959 | 14 | 2,917 | 1,250 | 1,278 (1,204 to 1,337) | 1,342 | 1,338 |

The medians lie 2% to 3% above the replay and within the limits. The one clear miss is the slowest tenth of the first row, 6% above, whose lower limit is 1,285.

CAF20's times of the single directories came from runs with eight jobs. Five runs with nine have only directories that it knew. Their 45 jobs took 0.88 to 1.12 times what those times say, 0.98 at the median.

## 4. Machines apart from the dealing

Each study job first checks the same sources, so those seconds measure its machine. From the logs I estimated each directory's time as in CAF20. The longest study job of the 36 runs, with one cause taken away at a time:

| Seconds | Median | Nine tenths | Most |
| --- | ---: | ---: | ---: |
| As it was | 1,228 | 1,337 | 1,380 |
| By the model, with both causes | 1,233 | 1,339 | 1,383 |
| All machines alike: only the dealing is left | 1,071 | 1,116 | 1,168 |
| The work shared evenly: only the machines are left | 1,160 | 1,273 | 1,343 |

- **The dealing costs about 70 seconds and the machines about 160** at the median. In the slowest tenth it is 66 and 223. The machines are GitHub's, so only the first could be saved.
- **On equal machines `studies4` is the longest in 22 of 36 runs.** The others are `studies5` (6), `studies8` (4), `studies6` (3) and `studies7` (1). With eight jobs it was one job every time.
- **It isn't the number of files.** `studies4` has the fewest, 296 at the median, and the most work. With whole rounds of 20 directories the longest job changes as the study grows.

## 5. `agda-roots`

The audited roots are collected by two jobs. Seconds:

| Study jobs | Runs | Files | Share 1, median | Share 2, median | The longer one: median | Nine tenths | It decided the end |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 80 | 1,705 to 2,191 | 746 | 806 | 863 | 1,084 | 9 |
| 6 | 66 | 2,177 to 2,503 | 874 | 908 | 1,021 | 1,237 | 17 |
| 7 | 69 | 2,496 to 2,752 | 994 | 936 | 1,084 | 1,298 | 16 |
| 8 | 14 | 2,682 to 2,812 | 1,066 | 942 | 1,129 | 1,308 | 7 |
| 9, first half | 18 | 2,804 to 2,851 | 1,098 | 948 | 1,109 | 1,368 | 9 |
| 9, second half | 18 | 2,851 to 2,963 | 1,085 | 1,027 | 1,245 | 1,411 | 10 |

- **No hurry.** A line through all 265 runs, with each run's distance from it, gives 1,524 seconds for nine tenths of the runs at 3,250 files, and 1% of the runs with a share at the limit of 1,800.
- **Refreshing the recorded times won't help much.** The shares are balanced by [`cost.tsv`](../../agda/caf3/cost.tsv) of 26 December. In the last 18 runs their medians still differ by only 58 seconds. When the roots get too long, the remedy is a third share, and that is a change of its own.

## 6. Memory

**What was missing.** The logs of CI say nothing about memory, and that is still so: no figure here comes from GitHub's machines. CAF12 had measured modules one by one, for fewer than half of today's directories. So I ran the check's nine study parts on a machine with four cores and 15 GB, and [`watch.py`](../../agda/caf21/watch.py) read the memory of every Agda process twice a second. All 342 directories are measured, each once, and all nine parts passed.

| Part | Agda's processes at one moment | Its four largest directories, in any order |
| --- | ---: | ---: |
| `studies1` | 4,086 MB | 7,254 MB |
| `studies2` | 3,860 | 7,068 |
| `studies3` | 4,480 | 7,575 |
| `studies4` | 7,969 | 11,556 |
| `studies5` | 6,200 | **12,423** |
| `studies6` | 7,243 | 10,867 |
| `studies7` | 6,238 | 8,857 |
| `studies8` | 4,293 | 7,574 |
| `studies9` | 4,903 | 7,667 |

- **Nine jobs fit.** GitHub's machine has 16,000 MB. A job runs four directories at a time. Even if its four largest met with their peaks at one moment, it would need 12.4 GB. In this run the most was 8.0 GB.
- **A directory needs more than its modules did in CAF12**, 1.65 times at the median and up to 5.6 times, for the 148 directories that both have. Here one process checks many modules. CAF12's figures alone are therefore no basis for this question.
- **The largest** are `CA16E` with 4.5 GB, `CA25Q` with 4.3, `CA12F` with 4.1 and `CA33C` with 4.0. The median is 0.7 GB.
- **No dealing is safe by itself.** These four together would need 16.9 GB. They are in four different jobs now. The same bound for other numbers of jobs is 11.6 GB with seven, 14.1 with eight, 12.8 with ten and 12.1 with eleven. A change of the dealing should look at it again.

**What is still missing.** Each directory was measured once, and another run may need somewhat more. The jobs `agda-roots`, `modules` and `clients` weren't measured. The sums count memory that processes share more than once, so they are rather too high: the whole machine had 6.2 GB in use in `studies4`, where the processes add up to 8.0.

## 7. Larger studies, dealt as now

This is the replay of CAF20 with the new times, for orientation. New directories cost as much as those of the last round, 133 seconds each on the reference machine.

| Files | Longest study job, median | Nine tenths | Runs with a study job at the limit |
| ---: | ---: | ---: | ---: |
| 2,963 | 1,278 | 1,388 | 0.1% |
| 3,122 | 1,369 | 1,470 | 0.3% |
| 3,257 | 1,475 | 1,584 | 1.2% |
| 3,416 | 1,579 | 1,689 | 2.8% |

- **The two triggers fit together.** At about 3,250 files one run in ten comes close to 1,600 seconds.
- **They may be reached in two rounds.** The last round added 159 files. Another like it ends near 3,120, the one after near 3,280.
- **The new directories cost more.** CAF20 reckoned with 94 seconds for each. So its replay for 3,246 files, 1,384 and 1,484 seconds, was too good, and the row for 3,257 above replaces it.

## 8. The evening after

15 runs with nine jobs were made between 18:59 and 20:58 UTC, the first of the round of PR 1439. Seconds, medians with 95% limits:

| | The 36 runs | The 15 later ones |
| --- | ---: | ---: |
| Study files | 2,851 | 2,973 |
| Longest study job | 1,228 (1,196 to 1,295) | 1,343 (1,297 to 1,368) |
| The same on equal machines | 974 (944 to 998) | 1,030 (1,011 to 1,050) |
| Longer share of the roots | 1,220 (1,086 to 1,301) | 1,163 (1,087 to 1,338) |

- **The slowest job took 1,546 seconds.** It was `studies4`, on a machine that needed 299 seconds for the sources, the slowest of these runs, where 222 is the median. The landing of six changes at 21:18 UTC had 1,492, also in `studies4`, with 276 for the sources.
- **The machines were no slower as a whole.** The study is larger, and the longest job of each run was on one of the slower machines.
- **The replay of section 7 is somewhat too good.** With these runs' machines it says 1,294 seconds for the median at 2,963 files, and 1,399 for nine tenths. The runs had 1,343, and two of 15 took over 1,450.

The same replay, on these machines only:

| Files | Jobs | Longest study job, median | Nine tenths | Runs with a job of 1,600 or more |
| ---: | ---: | ---: | ---: | ---: |
| 3,122 | 9 | 1,386 | 1,483 | 1.3% |
| | 11 | 1,227 | 1,307 | 0.0% |
| 3,257 | 9 | 1,494 | 1,598 | 9.5% |
| | 11 | 1,302 | 1,393 | 0.4% |

**If a study job passes 1,600 seconds, eleven jobs are the candidate to look at first.** Ten would share the rounds of 20 directories badly (CAF20). Eleven fit in memory by the bound of section 6. They cost two more machines for each Agda run and don't help `agda-roots`. Nothing is changed or asked for now.

## 9. How it was measured

CAF17's `collect.sh` fetched the CI runs from 00:20 UTC on 29 December, where CAF20's records end, to 18:45. The runs of section 8 are those from 18:45 to 21:27. [`lines.sh`](../../agda/caf21/lines.sh) fetched the lines about directories from the logs. [`observe.py`](../../agda/caf21/observe.py) uses the landed functions of CAF14 and CAF16 to CAF20. In all runs the files of the study jobs add up to those of the tested tree. All requests only read. No workflow was changed, started or run again.

```
agda/caf17/collect.sh 2026-12-29T00:20:00Z 2026-12-29T18:45:00Z /tmp/caf21
agda/caf21/lines.sh /tmp/caf21 /tmp/caf21-lines 9
jq -r .head_sha /tmp/caf21/runs.jsonl | sort -u | xargs git fetch origin main
python3 agda/caf21/observe.py read /tmp/caf21 /tmp/caf21-lines
python3 agda/caf21/observe.py late /tmp/caf21-late   # made by collect.sh from 18:45 to 21:27
python3 agda/caf21/watch.py /tmp/memory &            # at the base; ends when /tmp/memory.stop exists
agda/scripts/check.sh studies{1..9} > /tmp/check
python3 agda/caf21/observe.py heard /tmp/memory /tmp/check
```

The local check took about two hours. A time limit of my own stopped it in `studies9`. I ran that part again from its start and joined the samples of the first eight parts with those of the new run.

| Command | Result |
| --- | --- |
| `rules`: small made-up cases | [11 of 11](../../agda/caf21/recorded/rules.txt) |
| `runs`: section 1 | [`runs.txt`](../../agda/caf21/recorded/runs.txt) |
| `times`: section 2 | [`times.txt`](../../agda/caf21/recorded/times.txt) |
| `minutes`: section 2, machine minutes | [`minutes.txt`](../../agda/caf21/recorded/minutes.txt) |
| `why`: sections 3 and 4 | [`why.txt`](../../agda/caf21/recorded/why.txt) |
| `roots`: section 5 | [`roots.txt`](../../agda/caf21/recorded/roots.txt) |
| `memory`: section 6 | [`memory.txt`](../../agda/caf21/recorded/memory.txt) |
| `room`: section 7 | [`room.txt`](../../agda/caf21/recorded/room.txt) |
| `later`: section 8 | [`later.txt`](../../agda/caf21/recorded/later.txt) |

Sixteen faults put into copies of the script are all noticed ([`mutants.txt`](../../agda/caf21/recorded/mutants.txt)).

## 10. Correction: a directory that the logs don't show

**The mistake.** A CI log says when Agda begins a module, not when it ends one. CAF20 and this step took the last line about a directory for its end. For CA25Q that was wrong by minutes: one Agda process went on without printing anything. The first run with eleven jobs showed it, since `studies10` took 1.32 times what the replay said.

**The true times** come from the local run of section 6. There `watch.py` saw each process twice a second, so it also shows when a directory began and ended. Brought to a machine with 200 seconds for the sources, CA25Q needs 466 seconds, and the next longest are CA33T (212), CA33N (197), CA33R (195) and CA33I (190).

**What this changes.** With nine jobs CA25Q was in `studies4`, which section 4 found the longest in 22 of 36 runs. The replay for the 3,073 files of `81f6c2a6d`, with the true times and the machines of section 8, in seconds:

| | Longest job, median | Nine tenths of the runs | Runs with a job of 1,600 or more |
| --- | ---: | ---: | ---: |
| Nine jobs | 1,400 | 1,535 | 3.4% |
| Nine jobs, with a faster proof in CA25Q | 1,382 | 1,511 | 2.3% |
| Eleven jobs | 1,267 | 1,403 | 0.3% |
| Eleven jobs, with the faster proof | 1,220 | 1,328 | 0.1% |

The eleven runs with nine jobs on 3,032 to 3,081 files had a median of 1,395 and 1,612 at the most, so the first row fits. These figures replace those of sections 7 and 8 for studies of this size. The scripts in `agda/caf21/` are unchanged and still read the logs.

**Other modules that work long without a word.** Seconds between the last line and the next, or the end of the process, in the same local run. None of them was changed or looked into, so whether they compute with an example, as CA25Q did, is open.

| Module | Seconds | Last announced |
| --- | ---: | --- |
| `CA25Q.Controls` | 416 | `CA25Q.Forms` |
| `CA12F.Cases` | 104 | `CA12F.Programs` |
| `CA33T.Controls` | 83 | `CA33I.Right` |
| `CA16E.Programs` | 70 | `CA16E.Rotated` |
| `CA33C.Controls` | 63 | `CA33C.Written` |
| `CA12E.Compare` | 51 | `CA12E.Produce` |

The left column names the module that asked for the others, so the time may belong to one between the two. Seven directories (CA31R, CA32D, CA32R, CA33D, CA33E, CA33F, CA33R) are also quiet for 29 to 50 seconds each around `CA30E.Controls`, which each of them checks again. `studies9` was read from a CI log, which shows only gaps between two lines.
