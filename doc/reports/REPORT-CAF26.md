# CAF26. Twelve runs with seventeen studies and four shares

Keep the current split under observation. The maximum study time fell from 1,607 to 1,414 seconds across the two windows, but Agda consumed another 41 machine minutes per run at the median. The roots verdict finished last among Agda jobs in the first four runs and three of the next eight. The smaller waits confound the comparison of elapsed time. These observations do not establish that the split made the queue shorter.

## Population and clocks

[Assignment](../TASK-AGDA-CA39.md#caf26) · [Trace](../trace/CAF26.md) · [Data and replay](../../agda/caf26/)

I took every Actions run created from 2027-01-01 23:00:00 UTC through 2027-01-02 05:10:25 UTC, closing before the #1762 push. This includes #1757's landing and ends after the #1761 push finished. All 46 runs succeeded, with zero cancellations, retries or timeouts. There were 836 successful jobs after dropping skips. Of the 23 runs executing Agda, 17 used fourteen studies and three shares, two tested the new layout before landing, and four used it from the push of #1757 ([53243042643](https://github.com/trbarbour/cleap/actions/runs/53243042643)) on. The remaining runs supply concurrency information. Different commits, job placement and arrival patterns limit the comparison.

For each job, wait is creation to start, work is start to completion. Machine minutes sum the durations of Agda jobs including modules, routes, clients, generator, collision and the verdict, divided by 60 without billing rounding. The clocks for the roots verdict, the last Agda job and all green start at workflow creation. They include dependency waits before a job exists. Each table cell gives the median of per-run observations and the range, in seconds except for machine minutes.

| Measure | Fourteen studies (17 runs) | Seventeen studies after landing (4 runs) |
| --- | ---: | ---: |
| Slowest study | 1470 (1375–1607) | 1313 (1270–1414) |
| Slowest share | 1236 (953–1531) | 1319.5 (1211–1391) |
| Largest Agda job wait | 275 (2–1243) | 17.5 (13–21) |
| Sum of Agda waits | 656 (46–17216) | 99 (78–123) |
| Agda machine minutes | 340.8 (311.5–363.7) | 382.0 (365.0–389.6) |
| Roots verdict | 1363 (1098–1948) | 1391 (1290–1464) |
| Last Agda job | 1609 (1460–2651) | 1391 (1290–1464) |
| All green | 1637 (1474–2666) | 1402.5 (1306–1481) |

The slowest new study was [9 in run 53244859307](https://github.com/trbarbour/cleap/actions/runs/53244859307), at 1,414 seconds. The slowest share was [3 in run 53249943610](https://github.com/trbarbour/cleap/actions/runs/53249943610), at 1,391. Share 4 was longest once, at 1,211 seconds. The old maxima came from study 10 in 53236993070 and share 1 in 53220604433.

## Overlap

A peer counts if even one of its jobs ran during an Agda job in the run being measured. I counted Agda jobs and Lean build, shadow build, imports, audit and self-tests in other runs within the window. Same-run Lean work, present for example in the #1757 push, is excluded from this classification. Overlap can start after a job has cleared the queue. These groups describe concurrency, not the cause of a delay.

| Layout | Other work | Runs | Median largest wait | Median machine minutes | Median all green |
| --- | --- | ---: | ---: | ---: | ---: |
| 14 | Agda and Lean | 15 | 281 | 337.0 | 1687 |
| 14 | Lean only | 2 | 22 | 343.8 | 1629 |
| 17 before landing | Agda only | 2 | 721.5 | 366.8 | 2077.5 |
| 17 after landing | Agda and Lean | 2 | 15.5 | 373.1 | 1375 |
| 17 after landing | Neither | 2 | 19 | 386.2 | 1421 |

The first pilot waited up to 1,128 seconds, with a longest study of 1,233. It reached all green in 2,520 seconds. A job timeout measures running time, so elapsed time alone would misclassify this delay.

## Progress and controls

The GitHub Actions logs for all twelve post-landing routes, clients and generator jobs contain 32 I51 lines. The first and subsequent intervals in the reported shell clock were 60–61 seconds. All module increments agree with the preceding count. The longest trace spans 302 seconds. These are samples of live work, with no inference about completion after the last line. I51 targets these three parts. The long studies and roots have their own output.

The disposable tests read four synthetic, closed evidence files through the landed CAF3 reader and join. Four complete records passed. Omitting share 4, changing its commit, tree, roots or toolchain, or supplying the first share's payload in the fourth envelope each gave NoVerdict for the intended reason. The tree mismatch also uses the “another commit” diagnostic. A second test killed the reporter at startup on a copy of the landed script using CAF25's Agda stand-in. The good generator still exited 0 and the faulty one 1, with no child left. These test evidence handling and shell behaviour, without compiling a new collector or changing live jobs.

## Repeat through #1771

The first sample warranted another look after ten post-landing Agda runs.
The second window covers the next 24 workflow starts from 05:10:26 UTC
through 10:48:31 UTC on the same day. It contains eight further Agda
runs. All eight passed, with no cancellations or retries. The workflow
population includes two failed jobs in a Lean-only run and 14 jobs still
open at the cutoff. Those open jobs contribute overlap only through the
cutoff. The two overlapping Agda observations include main and a PR.

| Peers in the combined sample | Runs | Median machine minutes | Median slowest study (s) | Median slowest share (s) | Median all green (s) |
| --- | ---: | ---: | ---: | ---: | ---: |
| None | 5 | 382.8 | 1,345 | 1,364 | 1,469 |
| Lean only | 3 | 381.6 | 1,338 | 1,284 | 1,391 |
| Agda only | 2 | 399.2 | 1,390.5 | 1,181 | 1,420 |
| Both | 2 | 373.1 | 1,342 | 1,288 | 1,375 |
| All | 12 | 382.2 | 1,348 | 1,279 | 1,420 |

Across all twelve runs the longest study still took 1,414 seconds.
The longest share is now [share 2 in run 53267035779](https://github.com/trbarbour/cleap/actions/runs/53267035779)
at 1,493 seconds. Maximum queue delay per run ranged from 13 to 86
seconds with median 19.5. The median sum of queue delays was 117.5
seconds. The roots verdict took 1,078–1,567 seconds. The last Agda job
finished at 1,290–1,567 seconds and all green at 1,306–1,579 seconds
from workflow creation. Machine time
stayed close to the first estimate. Five of the eight new runs waited
on a study after the roots verdict. Concentrating on shares alone would
miss that variation.

## Next observation

Recheck at twenty post-landing Agda runs, or earlier at a study or share duration of 1,600 seconds. This leaves 200 seconds to the current job limit. For a repeat offender first replay redistribution of its heaviest groups or roots across the existing workers on copies. Keep queue-only delays separate, especially when two 26-job runs overlap. No workflow or retry change is proposed from these twelve runs.

## Reproduction

On #1761 (`ab819a023895d5cc5451345a831ba019b23b910b`) with just this study added, run `python3 agda/caf26/observe.py` and `python3 agda/caf26/faults.py` (Python 3.12, Linux). Both passed. The first prints every run and the group summaries. The second uses temporary copies and needs the Git checkout. Run with assertions enabled.

`jobs.tsv` holds run ID, workflow creation, job ID, job name, creation, start and completion in UTC. To refresh a disposable copy use `python3 agda/caf26/collect.py > jobs-again.tsv` with authenticated gh and compare sorted lines. The collector refuses changed populations or attempts. For `progress.tsv`, read the Actions log for each listed job ID and extract the elapsed seconds, modules finished and increment from each “progress after” line, in order. Each row has run ID, job ID, part and comma-separated elapsed/count/increment triples. Only those numbers are retained. The progress replay checks coverage and arithmetic.


For the extension run `python3 agda/caf26/repeat.py` from the root.
Use `python3 agda/caf26/repeat.py fetch` to reconstruct the additional
rows in a temporary file. The columns follow jobs.tsv with two extra fields
for status at the cutoff and attempt. The end timestamp is clipped to the
cutoff. Both windows use the same overlap and aggregation code.
Each replay moves the roots verdict to the front of every run and checks
that all peer classifications stay the same. This catches consuming a
peer iterator on just the first job. Comparing all pairs left the recorded
groups and medians unchanged.
