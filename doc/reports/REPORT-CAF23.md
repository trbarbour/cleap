# CAF23: the next limit of the Agda check in CI

31 December 2026 · Base `001d878051e87f7514eb0b44309bd2989dde4260` (PR 1569) · Brief: CAF23 in [`doc/TASK-AGDA-CA36.md`](https://github.com/trbarbour/cleap/pull/1571) · [Trace](../trace/CAF23.md) · Everything is under [`agda/caf23/`](../../agda/caf23/)

## 1. Results

1. **The roots were the next limit, and the study jobs are the one after it.** Share 1 of `agda-roots` took 1,675 and 1,624 seconds in two runs of 30 December, of 1,800. Then the balance was repaired (2), and the study passed 3,400 files. Since then the study jobs are the nearer limit: 1,554 seconds at the most.
2. **The reason was an old list of times.** The roots are divided between the two shares by [`caf3/cost.tsv`](../../agda/caf3/cost.tsv), which knew 573 of 2,091 modules, from 26 December. With CAF22's times for 1,959 modules, the longer share took 9.5% less here. **That is in `main`** since [PR 1599](https://github.com/trbarbour/cleap/pull/1599).
3. **Moving slow proofs doesn't help the roots.** With two or seven of them moved, the shares took as long as before, or 1 to 3% longer, which is within the noise.
4. **Nor does it shorten the study job by an amount that shows.** `studies6` took 702 seconds in the mean of two runs unchanged, 702 with two proofs moved and 712 with seven. The directories that import the proofs do get faster, by 10 and 19%, but they are a quarter of the job.
5. **A third share for the roots.** In one trial the three shares took 942, 1,001 and 1,022 seconds, where two took 1,403 to 1,542. The coordinator agreed, and it is [PR 1623](https://github.com/trbarbour/cleap/pull/1623).
6. **14 study jobs before the next round's packages open**, agreed by the coordinator. By replay, a study job reaches 1,600 seconds in 3% of the runs one round after the base, which is where `main` is now, and in 9% after two. With 14 jobs it is under 0.5%.

Section 6 is the plan, with its owners and the way back. No step of it changes a check, a root or a time limit.

## 2. Observed in CI

71 runs since CAF22's nine, from 30 December 05:29 to 31 December 02:18 UTC. 66 passed. Together with CAF22's, by size, in seconds:

| Files | Runs | Longest study job, median | Most | Longer share of the roots, median | Most | Runs whose last job was a share |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 3,073 to 3,126 | 14 | 1,310 | 1,404 | 1,157 | 1,487 | 5 |
| 3,171 to 3,202 | 14 | 1,300 | 1,502 | 1,170 | 1,461 | 4 |
| 3,223 to 3,263 | 9 | 1,351 | 1,424 | 1,262 | 1,489 | 3 |
| 3,275 to 3,290 | 23 | 1,356 | 1,548 | 1,307 | 1,624 | 10 |
| 3,336 to 3,439 | 15 | 1,469 | 1,554 | 1,347 | 1,484 | 2 |

And the shares alone, from 3,275 files on, by how the tested tree divides the roots:

| Division | Files | Runs | Longer share, median | Most | How much longer than the shortest, median | Most |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 shares, times of 26 December | 3,275 to 3,290 | 19 | 1,307 | 1,624 | 18% | 96% |
| 2 shares, times of CAF22 | 3,277 to 3,439 | 18 | 1,350 | 1,484 | 14% | 65% |
| 3 shares, times of CAF22 | 3,431 | 1 | 1,185 | | 59% | |

- **At 1,600 seconds:** share 1 in [52837223181](https://github.com/trbarbour/cleap/actions/runs/52837223181) (1,675, a run that failed for another reason) and in [52852684079](https://github.com/trbarbour/cleap/actions/runs/52852684079) (1,624, beside 829 for share 2). At 3,400 files: ten runs, the last ones. `main` has 3,431.
- **The five that failed** did so for what they checked, not for time: two verdicts of the audit after about a minute, and three study jobs after 67, 1,224 and 1,291 seconds. One was started again.
- **After PR 1599** no share took more than 1,484 seconds, though the study has 150 files more. The median didn't fall, for that reason and because the machines differ.
- **Machines differ.** The same share of nearly the same tree took from 829 to 1,334 seconds. So one run of CI can't show a gain of 10%, and the comparisons below were made on one machine.

**CA19F's imports.** [PR 1563](https://github.com/trbarbour/cleap/pull/1563) made CA19F check 129 modules of the study instead of 78. The 51 come from 21 directories, and the 47 that CAF22 timed take 37 seconds. No other directory imports CA19F's new modules, so it stays with that one job. The roots don't get longer by it, since they check each module once anyway.

**The moved proofs' importers.** The seven `Controls` modules are checked in more directories than at CAF22's base, of 382 now and 362 then: `CA30R.Controls` in 24 (18 then), `CA31D.Controls` in 22 (16), `CA24K.Controls` in 46 (38).

## 3. Calculated: the shares of the roots

The seconds of the modules that each share checks, from CAF22's times, with the landed `shares.divide`. Nothing was run for this table.

| Proofs moved | Divided by the times of | Two shares | Three shares |
| --- | --- | ---: | ---: |
| none | 26 December | 1,765 and 1,337 | 1,019, 1,098 and 1,220 |
| none | CAF22 | 1,501 and 1,501 | 1,145, 1,146 and 1,144 |
| two | CAF22 | 1,561 and 1,560 | 1,152, 1,150 and 1,151 |
| seven | CAF22 | 1,530 and 1,530 | 1,133, 1,131 and 1,132 |

- **The new times** take 15% off the longer share.
- **Moving proofs does nothing here.** Each share checks a module once, however many import it. Both shares check all seven `Controls`, so a moved proof saves one of its two checks at most. The division is made by a simple rule, one study after the other, and it lands on slightly worse overlaps when it is given the moved proofs. That is chance, not a law.
- **A third share** takes another 24% off. What more than one share checks grows only from 632 to 736 seconds.

CAF21 said that newer times would hardly help. That no longer holds, because nearly three quarters of the modules had no time by now.

## 4. Measured here: the shares of the roots

`shares.py collect` for both shares side by side on one machine, with nothing else running. Each series runs forwards and then backwards, so that a slow drift of the machine falls on all copies alike. Seconds:

| Series | Copy | Share 1 | Share 2 | Longer one, mean | Against unchanged |
| --- | --- | ---: | ---: | ---: | ---: |
| 1 | unchanged | 1,723 and 1,566 | 1,377 and 1,235 | 1,644 | |
| 1 | newer times | 1,403 and 1,523 | 1,435 and 1,542 | 1,488 | -9.5% |
| 2 | unchanged | 1,566 and 1,508 | 1,235 and 1,207 | 1,537 | |
| 2 | two proofs moved | 1,611 and 1,554 | 1,286 and 1,251 | 1,582 | +3.0% |
| 2 | seven proofs moved | 1,526 and 1,580 | 1,239 and 1,280 | 1,553 | +1.0% |

- **Noise.** The same share of the same copy differed by up to 10.9% in series 1 and 3.8% in series 2. So the 1% and 3% of the moved proofs mean "no gain", and not "slower".
- **The balance is surer than the 9.5%.** The shares ran side by side, so the machine's speed cancels out: they were 25% and 27% apart with the old times, and 2% and 1% with the new ones.
- Series 2 uses the old division, as the base has it, so only the proofs differ from "unchanged".

**Three shares, once.** On the same base with the newer times, shares 1 and 2 ran side by side and took 942 and 1,001 seconds. Share 3 ran after them, for a part of the time beside one other Agda process, and took 1,022. The longest is 31% below the mean of the longer of two. The calculation says 24%, and a single run can't tell these apart.

## 5. The study jobs

**Measured here: the job `studies6`**, the real one with its refused programs, alone on the machine, in the order unchanged, two, seven, seven, two, unchanged. All six runs passed. Seconds from the first directory to the last; the sources before them take about 5 minutes more:

| Copy | First round | Second | Mean | Directories that import a moved proof, added | The others, added | The mean, with the others alike |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| unchanged | 732 | 672 | 702 | 728 | 1,916 | |
| two proofs moved | 742 | 663 | 702 | 658 | 1,912 | +0.3% |
| seven proofs moved | 761 | 664 | 712 | 589 | 2,022 | -3.8% |

- **The proofs' own importers gain**, 70 and 139 seconds of one processor, as CAF22 said. Four directories run at a time, so at the best that is 18 and 35 seconds of the job.
- **The job doesn't show it.** The two rounds of one copy are 9 to 14% apart, and the other directories, whose text is the same in all copies, 9 to 14% too. CAF22 measured 6 and 10% less with seven, in two pairs. Here it is 0 to 4%. Both fit a true gain of a few per cent.

**Calculated: later rounds.** CAF22's replay on the machines seen since, where a new directory counts as the mean of the last round's. The true longest job was longer: 1,469 seconds in the median of the 15 runs above, where the row for one round says 1,371.

| Rounds of 20 after the base | Study jobs | Median | Nine tenths | Runs with 1,600 s or more |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 11 | 1,283 | 1,400 | 0.6% |
| 1 | 11 | 1,371 | 1,498 | 2.7% |
| 1, seven proofs moved | 11 | 1,337 | 1,463 | 1.7% |
| 1 | 13 | 1,242 | 1,362 | 0.3% |
| 2 | 11 | 1,462 | 1,595 | 9.4% |
| 2, seven proofs moved | 11 | 1,433 | 1,566 | 6.4% |
| 2 | 13 | 1,325 | 1,449 | 1.3% |
| 2 | 14 | 1,264 | 1,378 | 0.3% |

Moving seven proofs buys less than half a round. Three more jobs buy more than two.

## 6. The plan

| | Step | Owner | State | The way back |
| ---: | --- | --- | --- | --- |
| 1 | Newer times in `caf3/cost.tsv` | this thread | in `main`, [PR 1599](https://github.com/trbarbour/cleap/pull/1599) | revert the commit; only the balance changes |
| 2 | A third share for the roots | this thread | [PR 1623](https://github.com/trbarbour/cleap/pull/1623), agreed by the coordinator | revert the commit |
| 3 | 14 study jobs in place of eleven | this thread | built and agreed by the coordinator, to land after step 2 | revert the commit |
| | Move two or seven slow proofs | the threads of those steps | **not proposed** | |

**Step 3, the patch.** In `agda/scripts/check.sh` three more names in `STUDIES` and in `PARTS`, with a function of two lines for each. In `ci.yml` the same three in the matrix of the job `agda`. One sentence in `doc/CHECKS.md` and in the trace of CAF6. [PR 1496](https://github.com/trbarbour/cleap/pull/1496) did the same for eleven. The routing self-test holds the two lists to each other. As with eleven, a directory is dealt to its job by its place in the sorted list, so none is left out. Seconds of all directories stay the same, and each new job checks the sources once more, about 5 machine minutes. 

**Room on GitHub.** An Agda run had 18 long jobs side by side. It has 19 with step 2 and 22 with step 3. In these records GitHub never ran more than 40 of our jobs at once, and jobs waited whenever 40 ran, which is [its limit for the Pro plan](https://docs.github.com/en/actions/reference/limits). So one run fits, and of two that start together four jobs wait. A simulation, one round on and with the medians of the short jobs, gives the minutes until each run's last long job ends ([`room.txt`](../../agda/caf23/recorded/room.txt)):

| Study jobs, shares | One run | Two together | Two, beside six other jobs | Three together |
| --- | ---: | ---: | ---: | ---: |
| 11, 2 | 25 | 25 and 25 | 25 and 28 | 25, 25 and 31 |
| 11, 3 | 19 | 19 and 19 | 19 and 22 | 19, 19 and 36 |
| 14, 3 | 19 | 19 and 22 | 19 and 25 | 19, 22 and 34 |

So the 14 jobs buy room to the limit, and no time: a run then ends with its roots. When two runs meet, the second one ends about 3 minutes later than with 11 jobs. Three runs at once are slower than before, so the integrator's turns still matter. Waiting doesn't count towards the 1,800 seconds.

**Why 14 and not 13.** 13 is enough for one more round (0.3%), and has 1.3% after two. A round has twenty directories, so a number of jobs that shares a factor with 20 could give all large directories of a kind to one job. 14 shares the factor 2 with it. That did no harm in the replay, which uses the real names and times. 12 and 10 were ruled out for this in CAF21.

**Why not the moved proofs.** The patch is ready ([`patch.py`](../../agda/caf23/patch.py)): 35 files for seven proofs, with their inventory lines, lists of roots and traces, in the files of seven steps. It passes the whole audit. But it does nothing for the roots, and for the study jobs it buys less than half a round. CAF22's rule for new steps still stands: a closed proof that takes seconds belongs in a module that no other step imports.

**Look again** when any Agda job takes 1,600 seconds, or at 3,600 files. `main` had 3,431 on 31 December at 01:30 UTC, so the mark of 3,400 is passed, and step 3 answers it.

## 7. What was checked on the private copies

The copies are the base with nothing but the named change, each with its own commit. The outputs are in [`recorded/checks.txt`](../../agda/caf23/recorded/checks.txt).

| Check | Two moved | Seven moved | Three shares |
| --- | --- | --- | --- |
| Inventory against the tree, lists of roots | passed | passed | passed |
| Traces | ok | ok | |
| The whole audit, with the evidence of all shares | passed | passed | passed |
| The seven directories, with their 24 refused programs | accepted, and all refused as named | the same | |

- **A missing inventory line** for `CA31D.All` is a finding of the gate.
- **A false moved proof.** In one more copy, `all-small` in `CA31D/All.agda` says 1 instead of 0. The study's check doesn't accept the file and ends with 1. The audit's collector refuses the root with `0 != 1`, where it accepts the true one.
- **Evidence for three shares** that is missing, doubled or from another tree gives no verdict, which isn't a pass.

## 8. Limits

- Everything measured here ran on one machine with four processors. GitHub's differ by up to 40% from each other.
- The three shares were timed once.
- The tables of section 3 and of the later rounds are calculations. The 20 directories of the last round were never timed, and count as the mean of the round before.
- The replay is too good by some 7% for the longest job of today. So its shares of runs at 1,600 seconds are too small.
- Nothing in this step's own change touches the check, the workflow, the pin or a landed study. The two changes of the plan have their own PRs.
