# CAF16: five study jobs, measured on GitHub

27 December 2026 · Base `b19ded70933e805712f383c5b68402905aaaf960` (PR 1143) · Brief: CAF16 in `doc/TASK-AGDA-CA29.md` ([PR 1148](https://github.com/trbarbour/cleap/pull/1148)) · [Trace](../trace/CAF16.md) · Everything is under [`agda/caf16/`](../../agda/caf16/)

## 1. Results

[PR 1006](https://github.com/trbarbour/cleap/pull/1006) divided the Agda study among five CI jobs instead of three. It landed on 27 December at 05:36 UTC. I compared the runs before and after with GitHub's own times: 531 runs from 26 December 12:08 to 27 December 14:40 UTC, 150 of them usable with three or five study jobs.

Runs of like size, medians:

| | Three jobs (40 runs) | Five jobs (4 runs) | Change |
| --- | ---: | ---: | ---: |
| Files checked | 1,647 | 1,674 | |
| Slowest study job | 1,234 s | 956 s | −278 s |
| Whole run, from its start to its verdict | 1,307 s | 1,012 s | −295 s |
| Study jobs together | 3,241 s | 4,010 s | +768 s |
| All Agda jobs together | 5,702 s | 6,630 s | +928 s |

Only four runs with five jobs were still that small. Lines through all 150 runs agree: at 1,700 files the slowest study job takes 1,275 seconds with three jobs and 963 with five.

1. **Five jobs do what CAF14 predicted.** It said 338 seconds less in the slowest job and 660 more in all. Measured: 278 less and 768 more.
2. **They still pay when waiting for machines is counted.** Replaying the queue of that time, runs like today's would take 1,651 seconds on average with three jobs and 1,278 with five. In the two most crowded hours the medians are 1,585 and 1,425 (section 3).
3. **The study has grown back into the time that was saved.** It went from 1,449 to 2,159 files on `main` in 18 hours. At 2,100 files and more the slowest of five jobs takes 1,256 seconds at the median and up to 1,419. The limit is 1,800.
4. **At most 40 jobs run at once,** Lean and Agda together. Of the 682 jobs that waited longer than a minute, 674 started when at least 35 others were running.
5. **CAF15's better schedules would drown in the noise.** They promised 51 to 87 seconds. The same files checked twice, in a landing and then on `main`, differ by 79 seconds at the median and by up to 435.

**I recommend no change now, and a sixth job when the study passes about 2,400 files.** The slowest job is then near 1,400 seconds, and a slow machine can add a quarter. A sixth job today would shorten the median run by about 100 seconds and lengthen the slowest tenth by about as much. A table of times to order the groups isn't worth keeping.

## 2. How it was measured

[`ends.py`](../../agda/caf16/ends.py) works on records alone.

| Record | From |
| --- | --- |
| [`runs.tsv`](../../agda/caf16/recorded/runs.tsv), 531 runs | `gh api repos/…/actions/runs?created=…` |
| [`jobs.tsv`](../../agda/caf16/recorded/jobs.tsv), 5,845 jobs with their times, skipped ones left out | `gh api repos/…/actions/runs/ID/jobs?filter=all` |
| [`sizes.tsv`](../../agda/caf16/recorded/sizes.tsv), files and setup of 606 study jobs | The logs, `gh api repos/…/actions/jobs/ID/logs` |

All requests only read. No workflow was changed, started or run again.

- **Gated or waiting.** `needs` in `ci.yml` says which jobs wait for which, and a check holds my copy to the workflow. A job waits for a machine from the end of the last job that it needs. The time before that is gating: a median of 14 seconds, for the job `changes`. GitHub lists each job within 2 seconds of the moment that this rule gives.
- **The deciding path** goes back from the verdict to the last job that it waited for, and so on. The parts must add up to the whole run. A study job was the longest on it in 72 of 74 runs with three jobs and 67 of 76 with five. In the others it was a share of `agda-roots`, which further study jobs wouldn't shorten.
- **Setup.** Toolchain and sources take 258 seconds in each study job.
- **Like size** means within 25 files of a run of the other kind.
- **Left out:** three failed runs with three jobs and one cancelled run with five. Two runs were not finished.
- **Runs started again:** two, both of Lean changes. GitHub lists the jobs that didn't run again under the new attempt too, with their old times. Counting them would count their machine time twice.
- **Cancelled jobs:** eight, with 3,198 seconds of machine time.

| Command | Result |
| --- | --- |
| `rules`: small made-up runs, among them jobs out of order, a retry, a run without an end and a cancelled job | [31 of 31](../../agda/caf16/recorded/rules.txt) |
| `runs`: what was recorded and what is left out | [`runs.txt`](../../agda/caf16/recorded/runs.txt) |
| `compare`: sections 1 and 4 | [`compare.txt`](../../agda/caf16/recorded/compare.txt) |
| `wait`: section 3 | [`wait.txt`](../../agda/caf16/recorded/wait.txt) |

Fifteen faults put into copies of the script are all noticed ([`mutants.txt`](../../agda/caf16/recorded/mutants.txt)).

## 3. Waiting for machines

CAF14 and CAF15 left this out. An Agda job waited longer than a minute in 27 of 74 runs with three study jobs and in 21 of 76 with five. The longest wait was 1,077 seconds, on 27 December shortly after 06:00 UTC, when several changes were pushed at once.

To compare numbers of jobs fairly, I replayed the queue: 40 machines, first come first served, all recorded jobs at the times when their runs began. With the jobs as they were, the model gives whole runs of 0.82 to 1.45 times the recorded time, with a median of 1.00. In it 678 jobs wait longer than a minute, against 682 in reality.

Then I changed the number of study jobs in the 76 runs that had five. Seconds:

| Study jobs | Slowest study job, median | Runs with a job over 1,800 | Whole run, median | A tenth takes longer than | Mean | 06:00 to 08:00, median |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 1,546 | 8 | 1,668 | 1,879 | 1,651 | 1,585 |
| 4 | 1,276 | 0 | 1,414 | 1,563 | 1,405 | 1,423 |
| 5 | 1,104 | 0 | 1,240 | 1,587 | 1,278 | 1,425 |
| 6 | 992 | 0 | 1,138 | 1,711 | 1,216 | 1,411 |
| 8 | 848 | 0 | 1,106 | 1,860 | 1,211 | 1,557 |

- **Three jobs would no longer do.** The slowest would take 1,546 seconds at the median, and in 8 of the 76 runs it would pass the limit and be stopped.
- **More than five jobs help the ordinary run and make the slowest tenth slower.** The setup is paid once more for each job, and the queue grows. With eight, the crowded hours get worse too.
- **What the model can't know:** people and the queue would have pushed at other times if runs had been shorter or longer. In the crowded hours it is too slow: it gives 1,425 seconds for five jobs, and the record says 1,267. So compare its rows with each other.
- **How the work is shared out** among another number of jobs is a model too. For 37 real runs with three jobs it predicts what five would take, and is at 0.98 times the line through the real five.

## 4. Growth and noise

| Files | Slowest of three jobs, median (range) | Slowest of five |
| --- | ---: | ---: |
| 1,500 to 1,599 | 1,123 (870 to 1,292) | 819, one run |
| 1,600 to 1,699 | 1,251 (952 to 1,320) | 927, one run |
| 1,700 to 1,799 | 1,279 (943 to 1,464) | 984 (763 to 1,116) |
| 1,900 to 1,999 | | 1,097 (983 to 1,234) |
| 2,000 to 2,099 | | 1,176 (1,012 to 1,314) |
| 2,100 to 2,199 | | 1,256 (1,066 to 1,419) |

- **Each file more adds about 0.64 seconds** to the slowest of five jobs. By that line it reaches 1,800 seconds at about 3,000 files, and at about 2,650 in a run as unlucky as the worst of the 76. CAF14 saw single jobs take 1.22 times what they should. That gives about 2,400 files as the point to act.
- **The pace was 39 files an hour** on `main` over these 18 hours, so that point is only about six hours of such work away.
- **The noise.** Sixteen landings were followed by a run of `main` on the same files. The slowest study job differed by 27 to 435 seconds. In 12 of the 16 pairs it differed by more than 51 seconds, CAF15's best gain on GitHub's times, and in 7 by more than its 87 by estimates.

## 5. What is missing

- GitHub doesn't say which processor a job got, so the noise can't be explained from these records.
- It doesn't say how many machines an account may use. The 40 are observed.
- Memory isn't measured here. CAF13 has the figures.
- These are 27 busy hours. Quiet days would show less waiting and the same work.
