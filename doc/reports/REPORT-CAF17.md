# CAF17: six study jobs, observed on GitHub

27 December 2026 · Base `087b1f369ed54d39dcb70968ec6951830119a4de` (PR 1199) · Brief: CAF17 in [`doc/TASK-AGDA-CA30.md`](https://github.com/trbarbour/cleap/pull/1203) · [Trace](../trace/CAF17.md) · Everything is under [`agda/caf17/`](../../agda/caf17/)

## 1. Results

[PR 1152](https://github.com/trbarbour/cleap/pull/1152) divided the Agda study among six CI jobs instead of five. It landed on 27 December at 16:00 UTC. I looked at the 233 CI runs from 05:00 to 20:00 UTC that day. 109 of them have usable study jobs: 80 with five and 29 with six.

The study grows, so only runs of like size are compared: within 25 files of a run of the other kind. That leaves 11 runs with five jobs and 13 with six, of 2,156 to 2,203 files. Seconds, with 95% limits in brackets:

| | Five jobs (11 runs) | Six jobs (13 runs) | Six minus five |
| --- | ---: | ---: | ---: |
| Longest study job, median | 1,305 (1,180 to 1,382) | 1,107 (1,081 to 1,213) | −198 (−266 to −72) |
| Longest study job, nine tenths of the runs | 1,382 (1,361 to unknown) | 1,281 (1,153 to unknown) | −101 (−347 to +33) |
| Whole run, median | 1,337 (1,213 to 1,413) | 1,210 (1,135 to 1,280) | −127 (−235 to −4) |
| Whole run, nine tenths | 1,413 (1,396 to unknown) | 1,316 (1,233 to unknown) | −97 (−300 to +81) |
| Longest wait of an Agda job for a machine, median | 18 (14 to 21) | 19 (17 to 22) | +1 (−2 to +7) |
| The same, nine tenths | 21 (19 to unknown) | 122 (21 to unknown) | +101 (−1 to +192) |
| Machine time of all Agda jobs, median | 8,413 (7,837 to 8,708) | 8,599 (8,389 to 8,928) | +186 (−109 to +611) |

1. **The ordinary run is shorter.** The longest study job takes about 200 seconds less and the whole run about 130 less. Both limits exclude zero, the second one barely. CAF16's replay had said 112 and 102, for smaller studies.
2. **The slow tail isn't decided yet.** With so few runs the data gives no upper limit for the slowest tenth, for five jobs or for six. That takes 36 runs of like size.
3. **No study job came near the limit.** None of 579 was stopped at 1,800 seconds, and no run with study jobs was started again. The longest of the 174 jobs in runs with six took 1,394 seconds.
4. **The cost is small and uncertain.** About 190 seconds more machine time for a run, where CAF16 predicted 258. The limits include zero.
5. **The machine explains most of the scatter** (section 3).
6. **In 8 of 29 runs with six jobs, a share of `agda-roots` decided when the run ended,** not a study job. With five it was 9 of 80. A seventh study job wouldn't shorten those runs.

**I recommend keeping six jobs and changing nothing.** The next look is due when 36 runs of like size exist, or when the study nears 2,900 files (section 4).

## 2. How it was measured

[`collect.sh`](../../agda/caf17/collect.sh) asks GitHub, with requests that only read. [`shards.py`](../../agda/caf17/shards.py) works on the records and uses CAF16's landed functions for the waiting, the deciding path and the machine time. No workflow was changed, started or run again.

To repeat it with more runs, from the repository's root:

```
agda/caf17/collect.sh 2026-12-27T05:00:00Z 2026-12-28T20:00:00Z /tmp/caf17
jq -r .head_sha /tmp/caf17/runs.jsonl | sort -u | xargs git fetch origin main
python3 agda/caf17/shards.py read /tmp/caf17
python3 agda/caf17/shards.py compare
```

- **Limits** come from the ordered sample itself and assume no distribution. They do assume independent runs. That is not quite so: a landing and the run of `main` after it check the same files. The limits of the differences come from drawing both samples again 4,000 times. For the slowest tenth of 11 or 13 runs they are only a rough guide.
- **A job stopped at the limit** would stay in the sample as a time without an upper end, and so would its whole run and its machine time. There was none. One run with five jobs is left out: it was cancelled after about 8 minutes.
- **A run that was started again** would count with its first attempt. Otherwise a slow run that was saved by a second attempt would vanish from the tail. There was none with study jobs.
- **Cache.** Agda jobs keep none, so there is nothing to match.
- **Changed studies.** Every run checks the whole study, so their number shouldn't matter, and nothing here says that it does. At like size with one changed study, 8 runs each: 1,225 seconds with five jobs, 1,107 with six. The other classes have one to three runs.

| Command | Result |
| --- | --- |
| `rules`: small made-up runs, among them a job at the limit, a retry, a group in two jobs and a shared landing | [35 of 35](../../agda/caf17/recorded/rules.txt) |
| `runs`: what was recorded, what is left out, the machines | [`runs.txt`](../../agda/caf17/recorded/runs.txt) |
| `compare`: sections 1, 3 and 4 | [`compare.txt`](../../agda/caf17/recorded/compare.txt) |
| `groups`: section 5 | [`groups.txt`](../../agda/caf17/recorded/groups.txt) |

Twenty faults put into copies of the script are all noticed ([`mutants.txt`](../../agda/caf17/recorded/mutants.txt)).

## 3. The machines

CAF16 couldn't explain why the same files take so different times. The logs help. Every study job first checks the same sources, so the time for that measures its machine. It ranges from 165 to 327 seconds. The log also names the machine's region: the median is 197 seconds in `us-west-2` and 262 in `eastus`.

Over all 574 study jobs, that time and the time for each file after it have a correlation of 0.77. If each job had run on a machine that needs 219 seconds for the sources, the median:

| Longest study job, like size | Five jobs | Six jobs | Six minus five |
| --- | ---: | ---: | ---: |
| As measured | 1,305 | 1,107 | −198 (−266 to −72) |
| On even machines | 1,089 | 1,002 | −87 (−128 to −56) |

So more than half of the measured gain in this small sample is luck with machines. About 90 seconds is the better estimate of what the sixth job itself saves. The more jobs a run has, the likelier one of them gets a slow machine, and no dealing of the groups prevents that.

## 4. Growth

With six jobs, a run takes up to 1.26 times what the line through all 29 gives for its size. That line is at 1,155 seconds for 2,400 files. Its slope isn't known well, because the 29 runs cover only 2,177 to 2,340 files. If each file adds five sixths of what it added with five jobs, a run as unlucky as the worst of the 29 reaches the limit at about 2,900 files. `main` had 2,177 files at 14:40 UTC and 2,340 at 19:25, which is 34 an hour. At that pace 2,900 is about 16 hours of work away.

This is an extrapolation from 29 runs. It says when to look again, not when to change something.

## 5. Nothing is counted twice

**The jobs of a run.** In all 109 runs no group was taken by two study jobs. In each of them the files of the study jobs add up to exactly the study's files in the tested tree, which `read` makes again with git from the commit and its base. It refuses anything else.

**A landing of several changes.** 17 landings with 85 changes used 135,811 seconds of machine time. Charging the whole run to each change would make 666,512, almost five times as much. For 13 landings every change also has a recorded run of its own, and the studies that the landing changes are exactly those of its changes together. The changes' own runs are other work and count too: 447,104 seconds, against 107,556 for these 13 landings.

**The integration log.** Section 3.24 gives "runner minutes on the landing head, median 127". `scripts/merge-log.py` takes the runs on each change's own last commit. For a change that landed in a group that is its own run (here the median is 129 minutes) and not the group's (134 minutes). So the 127 counts nothing twice, but it leaves the groups' runs out. Machine time for all of the landings is that of the changes' runs plus one run for each group.

## 6. What is missing

- **Runs of like size.** 11 and 13 are enough for a median and not for the tail. No more runs with five jobs will come, except from old branches. So the tail with six can be bounded later, and the comparison of the two tails probably never.
- **Crowded hours.** The runs with six jobs come from about four hours, and only a few of them waited long. The nine tenths of the wait, 122 seconds against 21, may be the hour and not the sixth job.
- **The processor.** GitHub gives the region, not the kind of processor. The sources' time stands in for it.
