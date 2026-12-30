# CAF22: eleven study jobs observed, whole processes, and proofs that are checked again and again

30 December 2026 · Base `7e6261fac493e606c37f0c6597398a549b8a5fa4` (PR 1505) · Brief: CAF22 in [`doc/TASK-AGDA-CA35.md`](https://github.com/trbarbour/cleap/pull/1507) · [Trace](../trace/CAF22.md) · Everything is under [`agda/caf22/`](../../agda/caf22/)

## 1. Results

The Agda study runs in eleven CI jobs since [PR 1496](https://github.com/trbarbour/cleap/pull/1496), which landed on 30 December at 02:30 UTC. Nine runs with eleven jobs had ended by 05:15, two of them on that change itself, with 3,073 to 3,125 files. All nine passed at the first attempt.

1. **Keep eleven.** The longest study job took 1,308 seconds in the median run and 1,404 at the most, of 1,800.
2. **CAF21's corrected replay holds, a little too good.** On the same sizes and machines it says 1,245 for the median. Over all 99 jobs, seen over said has the median 1.01.
3. **`agda-roots` is the nearer limit.** Its slowest share took 1,429 seconds, and it decided three of the nine runs. More study jobs don't help it.
4. **88% of the study jobs' time goes to checking modules again** that another directory checks too. Each directory starts without the interfaces of the others, on purpose.
5. **The quiet minutes at `CA30E.Controls` aren't its own.** Its proof takes 2 seconds. The time belongs to `CA30R.Controls` and `CA31D.Controls`, which had been announced before it. `CA12F.Cases` and `CA33T.Controls` do have a slow proof of their own.
6. **Proposal: move seven closed proofs to modules that nobody imports.** On a private copy the job `studies6` then takes 6% and 10% less, in two pairs of runs. Replayed for all eleven jobs, the longest one falls from 1,245 to 1,188 seconds. No statement and no proof changes.

**Look again** when any Agda job, a share of the roots included, takes 1,600 seconds, or at 3,400 study files, whichever comes first (section 6).

## 2. The runs

| Run | Sort | Files | Longest study job | Seconds | Replayed on its machines | Roots 1 | Roots 2 | Verdict after |
| --- | --- | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| [52646908238](https://github.com/trbarbour/cleap/actions/runs/52646908238) | change | 3,073 | `studies5` | 1,199 | 1,162 | 1,079 | 1,069 | 1,236 |
| [52660224002](https://github.com/trbarbour/cleap/actions/runs/52660224002) | change | 3,116 | `studies5` | 1,258 | 1,194 | 1,137 | 1,037 | 1,294 |
| [52663353889](https://github.com/trbarbour/cleap/actions/runs/52663353889) | main | 3,116 | `studies4` | 1,210 | 1,191 | 1,272 | 1,006 | 1,367 |
| [52663573298](https://github.com/trbarbour/cleap/actions/runs/52663573298) | change | 3,116 | `studies6` | 1,308 | 1,245 | 1,177 | 1,087 | 1,345 |
| [52666668768](https://github.com/trbarbour/cleap/actions/runs/52666668768) | main | 3,116 | `studies6` | 1,349 | 1,274 | 924 | 1,021 | 1,390 |
| [52666880934](https://github.com/trbarbour/cleap/actions/runs/52666880934) | change | 3,116 | `studies6` | 1,398 | 1,294 | 766 | 1,429 | 1,549 |
| [52672170902](https://github.com/trbarbour/cleap/actions/runs/52672170902) | main | 3,116 | `studies6` | 1,346 | 1,273 | 1,103 | 941 | 1,380 |
| [52680527020](https://github.com/trbarbour/cleap/actions/runs/52680527020) | change | 3,121 | `studies3` | 1,164 | 1,136 | 1,375 | 976 | 1,472 |
| [52680958090](https://github.com/trbarbour/cleap/actions/runs/52680958090) | change | 3,125 | `studies6` | 1,404 | 1,384 | 858 | 1,236 | 1,467 |

Seconds, beside CAF21's 15 last runs with nine jobs (2,970 to 3,032 files). 95% limits in brackets.

| Median | Nine jobs | Eleven jobs |
| --- | ---: | ---: |
| Longest study job | 1,343 (1,297 to 1,368) | 1,308 (1,199 to 1,398) |
| The same on equal machines | 1,030 (1,011 to 1,050) | 965 (914 to 1,026) |
| Longer share of the roots | 1,163 (1,087 to 1,338) | 1,177 (1,079 to 1,375) |
| Longest wait of an Agda job for a machine | 152 (22 to 219) | 21 (18 to 93) |
| Whole run, to its verdict | 1,472 (1,385 to 1,584) | 1,380 (1,294 to 1,472) |
| Machine minutes of the Agda jobs | 213 (212 to 225) | 244 (231 to 248) |

- **Retries:** none. No study job of the 99 was stopped, failed or started again.
- **Machine time.** The Agda jobs of a run take about 30 machine minutes more than with nine jobs. Two more jobs check the sources again, about 4 to 5 minutes each. The studies also grew by about 140 files.
- **The shorter wait** isn't an effect of the eleven jobs. The queue was emptier in these hours.
- **How sure this is.** Nine runs are few. That none was stopped shows only that fewer than 28% of such runs are, with 95% certainty. The limits of nine and eleven jobs overlap in every row but the one of the machine minutes.

## 3. Against the corrected replay

CAF21 section 10 said 1,220 seconds for the median and 1,328 for nine tenths of the runs, at 3,073 files. One run has exactly that size, and its longest study job took 1,199. The others are larger, so the replay was repeated with the true times of the new directories, on the machines that each run had.

| Longest study job | Median | Limits | Nine tenths |
| --- | ---: | ---: | ---: |
| Seen in the nine runs | 1,308 | 1,199 to 1,398 | 1,404 |
| Replayed on the same machines | 1,245 | 1,162 to 1,294 | 1,384 |

- **The single jobs fit.** Seen over said lies between 0.91 and 1.16. With nine jobs it was 0.88 to 1.29.
- **The longest one is 5% longer than said**, as one expects: the longest of eleven is often one that had bad luck.
- **`studies6` is the longest in five of the nine runs.** On equal machines its directories need 723 seconds, and those of the other jobs 563 to 667.
- **New directories.** The 20 of the last round were timed here. The two landed or proposed since, CA35A and CA35I, count as the mean of those.

## 4. Whole processes, and who owns the quiet time

A CI log says when Agda begins a module, and not when it ends one. Here `lives.py` watched the check of 30 directories, five times a second, with the file that each process was started for. `agda --profile=definitions` then gave the time of each definition.

| Module | Process, four at a time | Its slowest proof | Seconds alone | Verdict |
| --- | ---: | --- | ---: | --- |
| `CA12F.Cases` | 102 s, 4.7 GB | `nested-coins` | 49 | A silent proof of its own |
| `CA33T.Controls` | 156 s, 2.8 GB | `same-for-all` | 28 | A silent proof of its own. Its import `CA32T.Controls` adds 7 (`each-way`) |
| `CA30E.Controls` | 31 s, 0.3 GB | `all-tested` | 2 | Time under its name belongs to others |

**Why `CA30E.Controls` looks slow.** `CA31D.Controls` imports `CA30R.Controls`, and that imports `CA30E.Controls`. Agda announces a module before its imports. So `CA30E.Controls` is the last line when the two others begin their own proofs, 15 and 23 seconds long. CAF21 found seven directories quiet for 29 to 50 seconds there. The lines of one process show it (`recorded/imports.txt`):

```text
seconds
   9.1  Checking CA29D.Controls
  13.9  Checking CA30R.Controls
  13.9  Checking CA30E.Controls
  50.5  the process ends
```

The first line, `CA31D.Controls`, came at 0. After 13.9 seconds nothing is printed for 37 seconds, 2 of which are the proof of `CA30E.Controls`.

So a gap in a log names only the last import. To find the owner, profile the module that the process was started for.

**Memory.** The four largest directories of any of the eleven jobs need 12.2 GB together, 76% of a machine. CAF21 said 12.1. The largest process is `CA12F.Cases` with 4.7 GB. Nine directories were measured in both steps, with 0.90 to 1.17 times the earlier peak. GitHub's machines still report nothing, and `agda-roots` wasn't measured.

## 5. What is checked again

Checked once, the 1,901 modules of the study take 2,019 seconds of their own. In the 362 directories together there are 25,936 checks and 17,456 seconds.

| Module | Its own seconds | Directories | Seconds of the repeats |
| --- | ---: | ---: | ---: |
| `CA10F.Workload` | 2.2 | 288 | 638 |
| `CA10F.Linked` | 5.1 | 114 | 579 |
| `CA19F.Queries` | 10.3 | 55 | 557 |
| `CA11H.Linked` | 5.5 | 89 | 487 |
| `CA30R.Controls` | 26.2 | 18 | 445 |
| `CA31D.Controls` | 25.8 | 16 | 387 |
| `CA11H.Workload` | 3.2 | 116 | 366 |
| `CA11H.Lenient` | 6.3 | 57 | 355 |

These are seconds of one process on an otherwise idle machine. CAF6 found about 28% on 25 December, when the study jobs had 57 directories. The later ones build on each other much more.

Most of the list are large programs, whose text must be checked. `CA30R.Controls` and `CA31D.Controls` are different. Nearly all their time is one closed proof each, over 2,197 triples of blocks, and nobody who imports them needs it. Five more of these `Controls` are built the same way.

**The roots.** Their first share has 1,275 seconds of modules and the second 1,526, of which 574 are in both. So however they are balanced, one share has at least 1,400 with this overlap. Three shares would have about 1,125 each, if the overlap stays the same. That is the remedy when a share of the roots comes near the limit. It is an estimate, not a measurement.

## 6. When to look again

The replay on larger studies, on the machines of these runs. A new directory counts as the mean of the last round's.

| Files | Median | Nine tenths | Runs with a study job of 1,600 s or more |
| ---: | ---: | ---: | ---: |
| 3,116 | 1,245 | 1,350 | 0.1% |
| 3,266 | 1,292 | 1,393 | 0.3% |
| 3,416 | 1,380 | 1,490 | 1.7% |
| 3,566 | 1,471 | 1,585 | 8.0% |

The longest job was 5% longer than replayed. With that, nine tenths at 3,416 files come to about 1,565 seconds. So 3,400 files is the size at which to look, two rounds from now at the present growth. The time of 1,600 seconds stays as the other trigger, and it should count `agda-roots`.

## 7. The proposal, measured

**The change.** In CA24K, CA27F, CA28P, CA29D, CA30E, CA30R and CA31D the proof over all small cases leaves `Controls` for a new module `All` beside it. `Controls` keeps the definitions that others use. The audit checks `All` once, like every other module of the study, and so does its own directory. [`cut.py`](../../agda/caf22/cut.py) does this in a private copy.

**One whole job, `studies6`, twice before and twice after**, alone on this machine. The second pair ran in the other order. Five of its 33 directories import a moved proof. All directories were accepted each time, with their refused programs. Seconds:

| Pair | Whole job | Five directories, added | The other 28, added | The job's change, with the 28 alike |
| --- | ---: | ---: | ---: | ---: |
| 1, before then after | 669 to 641 | 545 to 449 | 1,875 to 1,988 | -10% |
| 2, after then before | 746 to 633 | 589 to 441 | 2,163 to 1,956 | -6% |

The 28 directories check the same text in all four runs, yet they differ by up to 15%. That is this machine, not the move. So the last column takes it out. The five directories lose 22% over both pairs without that, and the whole job 10%.

**All eleven jobs, replayed** with the saving that was measured, on the machines of the nine runs:

| | Longest study job, median | Nine tenths |
| --- | ---: | ---: |
| Now | 1,245 | 1,350 |
| With the seven proofs moved | 1,188 | 1,283 |

The saving falls mostly on the longest jobs: 72 of 671 seconds in `studies5`, 59 of 709 in `studies6` and 62 of 677 in `studies8`, on equal machines. The seven proofs take 53 seconds together, and their repeats 1,036. `CA30R` and `CA31D` alone make 611 of these, so moving only those two is the smaller version.

**What it needs, if adopted.** Seven new modules, each with a `core-root` line in its step's inventory and in its list of roots, and the seven traces corrected. The files belong to the threads of those steps. It makes no job weaker: the same statements are checked. It doesn't shorten `agda-roots`, which checks each module once in any case.

**The rule behind it**, for new steps: a closed proof that takes seconds belongs in a module that no other step imports.

**Other ways, not measured.** A job could check the modules that several of its directories import once, before it starts them, as it does with the sources. By the module times that may save more, but the directories would no longer be checked apart from each other. That is a question about the check's guarantee, so it isn't proposed here.

## 8. Limits

- The local times come from two runs on one machine, joined by nine directories that both timed.
- The proposal was measured on one job, twice before and twice after. The figures for all eleven jobs are a replay.
- The times of definitions are single measurements.
- Nothing here changes the check, the workflow, the pin or a landed study.
