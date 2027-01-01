# CAF24: the Agda check in CI with 14 study jobs and three shares, observed

1 January 2027 · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` (PR 1632) · Brief: CAF24 in [`doc/TASK-AGDA-CA37.md`](https://github.com/trbarbour/cleap/pull/1637) · [Trace](../trace/CAF24.md) · Everything is under [`agda/caf24/`](../../agda/caf24/)

## 1. Results

1. **Keep 14 study jobs and three shares.** In 37 complete runs the longest study job took 1,289 seconds in the median and 1,453 at the most, of 1,800. The longest share of the roots took 1,250. No run was started again.
2. **The mark of 3,600 files is passed**, with 3,637 after the round's twenty packages. The seven runs from there on had 1,318 seconds in the median. By calculation, a study job reaches 1,600 seconds in 1% of the runs after one more round of this size, and in 6% after two.
3. **Look again at 3,900 files**, or when a study job or a share takes 1,600 seconds. That is in the second round from now. 17 study jobs would then be the next step (0.3% after two rounds).
4. **What costs time now is waiting for machines.** GitHub runs 40 of our jobs at once. With five or six other Agda runs at the time, the last Agda job waited 499 seconds in the median and 983 at the most, and the verdict came after 36 minutes, against 24 for a run alone. Waiting doesn't count towards the limit of a job.
5. **All injected faults were refused**: missing, doubled and stale shares of the real study, and messages of Agda's of up to 600 kB.
6. **One machine was four times as slow as the others**, and its log doesn't say why. A line each minute in the three quiet jobs would (section 6). That is a proposal; nothing in CI is changed here.

## 2. The runs

38 runs from 31 December 05:52 to 1 January 03:13 UTC, each with 14 study jobs and three shares: 37 passed and one failed. That one failed for what it checked (`CA37S/StillOne` was refused for another reason than it names), after 952 seconds. Seconds, medians with the least and the most; each run is in [`recorded/runs.txt`](../../agda/caf24/recorded/runs.txt):

| Files | Runs | Setup of a study job | Longest study job | Nine tenths at most | Longest share | Agda machine minutes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 3,458 to 3,493 | 25 | 258 | 1,282 (1,201 to 1,431) | 1,353 | 1,133 (829 to 1,237) | 303 |
| 3,537 to 3,546 | 5 | 259 | 1,289 (1,224 to 1,346) | | 1,192 (1,008 to 1,250) | 309 |
| 3,607 to 3,637 | 7 | 264 | 1,318 (1,274 to 1,453) | | 1,210 (1,029 to 1,231) | 328 |

- **Against eleven jobs.** CAF23's 15 runs of 3,336 to 3,439 files had 1,469 seconds in the median and 1,554 at the most. With more files, 14 jobs take 13% less.
- **Setup** is the toolchain and the check of the sources, before the first directory. It is a fifth of the longest job, and each job does it for itself.
- **No job is always the longest.** `studies2` was it in 8 runs, `studies5` in 7, `studies8` in 6, and eight others in the rest. In 35 of the 37 runs a study job was the longest of all Agda jobs, in one a share, and in one `routes` (section 6).
- **The shares** of one run are 29% apart in the median and 72% at the most. That is mostly the machines: no share is the longest as a rule, and all stay far from the limit. So `cost.tsv` needn't be renewed now.
- **How sure is this?** None of 37 reached 1,600 seconds, so with 95% certainty it is less than 8% of such runs, if they are independent. They overlap in time and share most of their files, so they aren't quite.

**The count of files.** The mark of 3,600 counts the files of the study jobs. The 3,528 that I gave for PR 1632 also had 70 files of the part `modules`. By the right count it was 3,458.

## 3. Waiting

`wait` is the longest time that an Agda job of the run stood in line for a machine. Other Agda runs are those whose study jobs ran at some moment of this run's Agda jobs.

| Other Agda runs at the time | Runs | Longest wait, median | Most | Verdict after, median | Most | Longest study job, median |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| none | 6 | 17 | 22 | 1,413 | 2,064 | 1,348 |
| one or two | 8 | 50 | 614 | 1,382 | 2,426 | 1,288 |
| three or four | 14 | 288 | 609 | 1,531 | 2,009 | 1,267 |
| five or six | 9 | 499 | 983 | 2,151 | 2,452 | 1,296 |

- **The limit of 40 is real.** 26 of the 37 runs had a job that waited for over a minute. While one did, 37 to 40 of our jobs ran nearly always, those of all workflows counted, and never more than 40.
- **Long jobs elsewhere count too.** On the morning of 31 December a trial of the weekly second kernel held 6 machines. The run of PR 1632 beside it waited 614 seconds.
- **Waiting doesn't make the jobs longer.** The longest study job is the same in all four rows, within the noise.
- The verdicts of 2,064 and 2,426 seconds belong to runs that also built the Lean library, so there the Agda jobs didn't decide.

The integrator's turns (two open Agda runs, also beside a landing) hold this in check. In this round up to six others overlapped, since a run that ends and one that begins both count. Fewer at once is the only remedy that costs nothing, and it is the integrator's choice.

## 4. Against CAF23's replay

CAF23 expected 1,190 seconds in the median for 14 jobs one round after its base, and nine tenths under 1,298. That is where the runs of 3,458 to 3,493 files are, and they had 1,282 and 1,353. So the replay was 7% too low in the median and 4% at nine tenths. On the machines that each run really had, a job took 6% longer than the model says in the median (0.90 to 1.27 times, 518 jobs). The model has no time for the directories of CA36 and CA37, and counts each as a mean one.

**Calculated: the next rounds**, by the same model with the machines and the errors of these 518 jobs ([`recorded/ahead.txt`](../../agda/caf24/recorded/ahead.txt)). For the trees that were observed it gives 1,251 and 1,329 seconds, where the runs had 1,282 and 1,318.

| Tree | Files | 14 jobs: median | Nine tenths | 1,600 s or more | 17 jobs: median | 1,600 s or more |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| after this round | 3,637 | 1,329 | 1,424 | 0.2% | 1,205 | 0.0% |
| one round more | 3,816 | 1,397 | 1,493 | 1.0% | 1,259 | 0.0% |
| two | 3,995 | 1,476 | 1,577 | 6.2% | 1,322 | 0.3% |
| three | 4,174 | 1,549 | 1,654 | 26.0% | 1,389 | 1.9% |

17 shares no factor with the twenty directories of a round. Three more jobs would make 25 long jobs of the 40, so two runs at once would wait more than now. That is a reason not to take the step before it is needed.

## 5. Faults

All on copies. Every wrong input gave "no verdict" or a failure, and none gave a pass.

| What | Cases | Where |
| --- | --- | --- |
| The small study of CAF8, with each of the three shares missing, doubled, cut, stale or under another number | 42 of 42 in the second run, 41 in the first | [`caf8/trial.py faults`](../../agda/caf8/trial.py), [`small.txt`](../../agda/caf24/recorded/small.txt) |
| The real study at the base, its 2,134 roots collected here: the same faults in the three files that `agda-verdict` reads | 23 of 23 | [`evidence.txt`](../../agda/caf24/recorded/evidence.txt) |
| Messages of 100, 140 and 600 kB, in the landed check and in a copy without I48's line | 14 of 14 | [`message.txt`](../../agda/caf24/recorded/message.txt) |

- **Stale evidence** is refused also when nothing under `agda/` has changed since, because the commit is compared and not only the tree.
- **I48's line is needed and is enough.** Without it a message of 140 kB fails with "Argument list too long", and one of 100 kB passes. With it, all sizes pass. A long message with another error than the file names, or without its words, is still refused. Of the 59 variables that `nix-shell` exports the script also sets `HOME` and `name`, and both are short.
- **In the audit** a root that Agda refuses with 600 kB leaves its share without evidence, and the verdict is none.
- **The one difference in the first run** came from this machine. Its Nix knows a `nixpkgs`, so `nix-shell` fetched a shell from there and said so, and the message got into the evidence's field `err`. The trial compares all bytes. The verdict reads that field only to explain a failure. CI's Nix has no `nixpkgs`, and takes the machine's own `bash`.
- CI's own files of evidence couldn't be fetched here, since this environment refuses the host. So the shares were collected anew: 1,448, 1,385 and 1,233 seconds.

## 6. A slow machine, and a proposal

`agda (routes)` took 1,536 seconds in [53039264916](https://github.com/trbarbour/cleap/actions/runs/53039264916), and 381 at the most in the 42 other runs recorded here. The change added nothing to that job. It checks and compiles three copies of the sources side by side and says nothing until one is done. All three were late together, by more than a thousand seconds, and ended within 22 seconds of each other. So it was the machine and not one of the copies. Whether it was slow all along or stood still for a while, the log can't say. It is the second such case in two days, after share 3 in the landing test of PR 1623, which reached the limit.

**Proposal, not adopted:** let `routes`, `clients` and `generator` print each minute what they are at, as the shares have done since PR 1623. The study jobs print each module anyway. It changes no check and shortens nothing. It only tells a hung machine from slow work, which is what one must know before a repeat. Owner: this thread; the way back is to revert it. Until then one repeat of a job that was cut off is right, and a second slow run is a reason to look.

## 7. Limits

- One evening and one night, one round. Machines differ by region and hour, and 37 overlapping runs are fewer than 37 independent ones.
- Under 3,500 files there are 25 runs, from 3,600 on only seven.
- The times of the next rounds are calculated, with each new directory as a mean one. A single slow proof can change them: CAF21 and CAF22 found several.
- That a new job number keeps the list of parts whole was checked for PR 1632 ([trace of CAF6](../trace/CAF6.md)) and not again.
