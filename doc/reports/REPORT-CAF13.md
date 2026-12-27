# CAF13: how much memory the study jobs need

27 December 2026 · Base `aa683e3` · Brief: CAF13 in `doc/TASK-AGDA-CA26.md` ([PR 975](https://github.com/trbarbour/cleap/pull/975)) · [Trace](../trace/CAF13.md) · Everything is under [`agda/caf13/`](../../agda/caf13/)

## 1. Results

Since [PR 847](https://github.com/trbarbour/cleap/pull/847) three jobs, `studies1` to `studies3`, check the Agda studies. Each checks the sources first, and then its groups of clients and refusals, four at a time. I ran the real script for each job on a machine like GitHub's, with 4 cores and 16 GB, and measured every run of Agda.

| | `studies1` | `studies2` | `studies3` |
| --- | ---: | ---: | ---: |
| Peak of the job, two runs | 6.2 and 5.5 GB | 5.6 and 6.7 GB | 3.2 and 3.2 GB |
| Largest single run | 4.7 GB | 4.1 GB | 3.3 GB |
| Bound for any order of the groups | 11.9 GB | 10.8 GB | 7.8 GB |

1. **The jobs have room enough.** The highest peak was 6.7 GB of 16.
2. **No order of the groups within a job can use up the machine**, by these figures: at most 11.9 GB.
3. **The margin is smaller if the studies are dealt out in another way,** and every new directory changes the dealing. If the four largest groups, `CA16E`, `CA12F`, `CA12E` and `CA11G`, came into one job and their largest files met, they would need 15.4 GB. That is nearly the whole machine. Today they are in all three jobs.
4. **Each file is checked by exactly one job:** 1,532 files in 161 groups, none missing and none twice ([`dealt.txt`](../../agda/caf13/recorded/dealt.txt)). The other 70 files lie beside the directories and belong to the job `modules`.
5. **What the script says of a killed run is misleading.** It is always red, but it calls the file "not accepted". One record for each run tells apart a mistake, a lack of memory, a cancelled job and a kill that nobody explains.

**I recommend no change to CI now.** Look again with `trials.py table` when a study adds a file that needs more than 3 GB, or when several of the four largest groups come into one job. With three groups at a time instead of four the bound for any dealing would be 12.1 GB, which is a calculation and not a trial. Large files are rare: 39 of 1,532 runs in the groups needed more than 1 GB.

## 2. How it was measured

[`shim.py`](../../agda/caf13/shim.py) stands in for `agda` in a disposable copy. It runs the real one in a control group of its own, and writes down its times, its exit code, GHC's own figures for the heap, and the kernel's for its memory. [`trials.py`](../../agda/caf13/trials.py) reads the memory of all runs together 20 times a second.

The script `agda/scripts/check.sh` is unchanged but for one line: the interfaces of the sources lie ready. The script checks the sources all the same. Checking them from nothing is the same in each job and was measured once: 287 seconds, one at a time, with a peak of 2.3 GB ([`sources.jsonl`](../../agda/caf13/recorded/sources.jsonl)).

## 3. Heap and memory

**The heap explains the memory.** In all 2,271 runs with GHC's figures, resident memory was 4 to 60 MB above what the heap had taken ([`table.txt`](../../agda/caf13/recorded/table.txt)). The heap itself takes about twice what is alive in it (1.9 to 2.9 times for the larger runs), since GHC copies it at a collection.

| The largest | Job | Alive, MB | Heap, MB | Resident, MB |
| --- | --- | ---: | ---: | ---: |
| `CA16E.Programs` | `studies1` | 2,153 | 4,671 | 4,713 |
| `CA12F.Cases` | `studies2` | 1,885 | 4,047 | 4,090 |
| `CA12E.Compare` | `studies1` | 1,601 | 3,299 | 3,342 |
| `CA11G.Cases` | `studies3` | 1,592 | 3,236 | 3,280 |
| `CA13F.Mistaken` | `studies2` | 1,302 | 2,853 | 2,896 |

**One at a time predicts several at once.** I ran the groups `CA16E`, `CA12E`, `CA12F` and `CA13F` one after another and then together. Together, each of the seven runs above 1 GB needed the same within 1%. In the whole jobs two of them needed more: `CA16E.Programs` 4% and `CA12F.Cases` 24%, 4,090 MB instead of 3,312. More was alive in the heap then, and I don't know why. So one run of a file isn't enough to foretell its need. I'd add a quarter.

| The four groups | Seconds | Peak, GB | Bound, GB |
| --- | ---: | ---: | ---: |
| One at a time | 536 | 4.5 | |
| Together | 241 | 8.4 | 14.1 |

**The bound** adds the largest runs of the four largest groups. A job runs four groups at most, and each has one Agda at a time, so no order can need more if each run needs what it needed here. The real peak is lower because the large files don't come at the same moment. It also changes from run to run: `studies2` had 5.6 GB once and 6.7 GB once.

## 4. Too little memory

The same four groups, with 6 GB from the kernel:

| | Result | Killed | Seconds | Waited | Lost to kills |
| --- | --- | ---: | ---: | ---: | ---: |
| As the script does it | Red | 2 | 237 | | 45 s |
| Calls wait until their memory is free | Green | 0 | 351 | 166 s | 0 s |

For the second row each call says what it needed in the run one at a time, and waits until that fits. It took 110 seconds more than with enough memory. So waiting would work if a machine ever were too small. It isn't needed now.

**On GitHub** I only read the records of jobs that had run anyway, 95 successful ones since PR 847 landed. None ran out of memory or was repeated. A job waited 7 or 8 seconds for a machine at the median and 391 at most, and then ran 901 to 992 seconds at the median. Two failed, both because a refusal had another message than expected.

## 5. Why a run ended

| What happened | How it is known |
| --- | --- |
| A mistake in the file | Agda's exit code and its message |
| Lack of memory | The kernel counts a kill in this run's own control group |
| The job was cancelled | The stand-in itself got the signal to stop |
| Unknown | A signal without either |

**Only a lack of memory may be repeated**, once and alone, and only if Agda had said nothing about the file. An unexplained kill isn't repeated, though calls wait for memory. This is stricter than CAF12's experiment, which took every signal 9 for a lack of memory. The review of CA25 pointed that out.

**Eleven cases on a small study** with the real script ([`cases.txt`](../../agda/caf13/recorded/cases.txt)) hold this: a wrong client, a client and a refusal killed by nobody known, a kill by the kernel, two large clients at once with and without a repeated run, the same with one of them wrong, and a job that is cancelled, also while a call waits for memory. The wrong one stays refused after the repeated run.

## 6. Limits

- **The bound is as good as the figures of single runs.** The need of one large file varied by 24%, and that is why the margin of 15.4 GB in 16 isn't one to rely on. Another version of Agda or GHC, or another setting of the collector, has other figures.
- **The kernel's count excludes files that were read,** which it can drop. It includes only Agda, and not the shell around it.
- **One machine, two runs of each job.** The table has the figures of the second. In the first my recorder lost 9 of 1,532 calls ([trace](../trace/CAF13.md)), so only its peaks are used ([`first.txt`](../../agda/caf13/recorded/first.txt)). GitHub's own machines weren't measured, and they keep some memory for themselves.
- **The control groups are those of Linux's version 1,** and need root. GitHub's machines have version 2.
- The job `modules` and the audit weren't measured.

## 7. Replay

```sh
python3 agda/caf13/trials.py rules                      # a second
python3 agda/caf13/trials.py cases                      # a minute
python3 agda/caf13/trials.py sources DIR                # five minutes
python3 agda/caf13/trials.py job DIR studies1 LOG       # 12 minutes; the same for studies2 and studies3
python3 agda/caf13/trials.py job DIR studies1 LOG --only CA16E,CA12E,CA12F,CA13F --serial
python3 agda/caf13/trials.py job DIR studies1 LOG --only CA16E,CA12E,CA12F,CA13F --memory 6000 --budget 6000 --needs SERIAL-LOG
python3 agda/caf13/trials.py dealt LOG LOG LOG
python3 agda/caf13/trials.py table LOG...
```

Run them as root, from the repository's root.
