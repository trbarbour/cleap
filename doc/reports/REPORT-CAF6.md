# Report: step CAF6 (what a new study costs the Agda check)

25 December 2026 · Claude for Timothy Barbour · Brief [CAF6](../TASK-AGDA-AFTER-559.md#caf6) · Trace [`doc/trace/CAF6.md`](../trace/CAF6.md) · **Figures are for main `597b1c5`**, and the comparison was repeated on the brief's base `699aec0` · Everything is under [`agda/caf6/`](../../agda/caf6/)

## 1. Answer

**Keep the present assignment.** An average study adds about 4 to 5 seconds to each of the two study jobs. A stable assignment moves no study when a new one arrives, but it balances the jobs worse and saves nothing, because nothing is kept from one run to the next.

**A better balance could shorten the check a little, but not by much.** The check waits for its longest job. In 62 recent runs on GitHub that was the audit gate (part `roots`) 32 times, `studies2` 26 times and `studies1` 4 times. Two study jobs of equal length would have ended the check 32 seconds earlier on average, of about 11 minutes.

| Whole job | GitHub, median of 62 runs | GitHub, range | Here, one run | Added by an average study, here |
| --- | ---: | ---: | ---: | ---: |
| `roots`, the audit | 592 s | 431 to 940 s | 748 s | about 8.6 s |
| `studies2` | 574 s | 420 to 850 s | 626 s | about 4.5 s |
| `studies1` | 514 s | 404 to 686 s | 571 s | about 4.5 s |
| `modules` | 366 s | 277 to 434 s | 432 s | nothing, unless it adds files beside the directories |

GitHub's times include the toolchain's installation, and the runs are of different commits, all of 25 December ([`hosted.tsv`](../../agda/caf6/recorded/hosted.tsv)). They were read from finished runs. The last column is an estimate (section 3).

## 2. How the check assigns studies

A *root* is a file that the check judges for itself: a client that Agda must accept, or a file that it must refuse. A *group* is a directory of roots, one for each study. The script finds the groups by their names, sorts them, and gives them to the two jobs in turn. The files beside the directories go to part `modules`.

| | Main `597b1c5` | `699aec0` |
| --- | ---: | ---: |
| Roots | 721 | 512 |
| In `modules` / `studies1` / `studies2` | 70 / 328 / 323 | 70 / 218 / 224 |
| Study directories | 57 | 37 |

[`manifest.tsv`](../../agda/caf6/recorded/manifest.tsv) lists each root once, with its group, its job under both rules and its expected error. The model of the rule is in [`assign.py`](../../agda/caf6/assign.py). **It agrees with the real script** on both commits: the same groups in the same order, and each root checked exactly once over the three jobs ([`verify.txt`](../../agda/caf6/recorded/verify.txt)). For that comparison a stand-in takes Agda's place.

## 3. What a study costs

**Measured:** the two study jobs do 2,049 seconds of work in their groups. One group needs 29 seconds in the median, 36 on average and 133 at most.

**Work done again:** each group starts from a copy of the checked sources, so a client that it imports from another study is checked again.

| In the two study jobs | |
| --- | ---: |
| Roots, each counted once | 651 |
| Checks of modules from other studies | 885 |
| Their share of the time | about 28%, or 573 s |

The share is a difference between two runs, so it is good to a few per cent. The list of these modules is exact: for all 57 groups the model gives what Agda said it checked ([`needs.txt`](../../agda/caf6/recorded/needs.txt)).

**This work is the same under every assignment,** since the copies belong to the groups and not to the jobs. No rule for dealing groups can save it.

**Estimated:** 36 seconds, spread over two jobs with four workers each, are 4.5 seconds for each job. For the audit I timed the collector with all 382 roots (726 s) and without every second study (200 roots, 486 s): 240 seconds for 28 studies. The smaller run still checked some modules of the studies left out, because others import them, so 8.6 seconds is a little low.

**Room to grow:** a job on GitHub may take 30 minutes. At the speed of this machine the audit would reach that after about 120 more average studies. GitHub's times vary much, and the slowest audit there took 940 seconds, so the room may be smaller.

## 4. The two rules

The alternative is [`by-name`](../../agda/caf6/assign.py): the SHA-256 of a directory's name decides its job. It needs no list and never moves a study. I fixed the rule before seeing its balance.

A copy of CA11E (24 s, a little under the median) was inserted under a new name. What moves was confirmed with the real script. The times are estimates from the measured seconds ([`insert.txt`](../../agda/caf6/recorded/insert.txt)).

| New study | Moved, in turn | Moved, by name | Groups of the longer job, in turn | By name |
| --- | ---: | ---: | ---: | ---: |
| None | | | 318 s | 326 s |
| Near the beginning | 56 of 57 | 0 | 325 s | 328 s |
| In the middle | 28 | 0 | 303 s | 332 s |
| At the end | 0 | 0 | 323 s | 332 s |
| At each place in turn, median | 28 (average) | 0 | 316 s | 326 s |

- **Balance.** With today's studies the fuller job has 5% more than half of the work in turn, and 15% by name. Over the study's own growth the medians are 5% and 22%, the worst cases 22% and 43%. On `699aec0` the picture is the same.
- **Coverage** is the same under both rules, and so is the repeated work.
- **The most that any rule could gain** for the longer study job is about a minute here. Perfect balance and order would end the groups after 256 seconds instead of 318.

**The clock doesn't separate the rules.** One run of each whole job ([`times.txt`](../../agda/caf6/recorded/times.txt)):

| Longer job | As it is | With the new study at the beginning |
| --- | ---: | ---: |
| In turn | 626 s | 620 s |
| By name | 645 s | 607 s |

The sources alone, the same work each time, took between 262 and 313 seconds in these runs. So a difference of 25 seconds means nothing here.

## 5. Faults

Each fault was put into a small study and checked with the pinned Agda, under both rules where they apply ([`cases.txt`](../../agda/caf6/recorded/cases.txt), 25 of 25 as expected).

| Fault | What the study jobs do |
| --- | --- |
| A refused file is accepted, or fails with another error, or for another reason, or names no error | One job fails and says so |
| A refused file is **deleted** | **Both pass.** The audit's inventory refuses it: exit 1, with the file's name |
| A directory without an Agda file | Both pass, and it takes no turn |
| The same directory name under clients and refusals | One group, each file once |
| The same module name on both sides | One job fails: Agda finds the name ambiguous |
| A group listed several times | Each root still checked once, or one job is empty and fails |
| **A rule that deals to a third job**, which nobody runs | **Both pass, and some files are never checked** |
| **The two jobs follow different rules** | **Both pass. Some files are checked twice** |

**The last two are the risk in changing the rule.** Each job compares its files only with its own idea of its share. Nobody checks that the shares together are everything. Today both jobs run one script with one rule, so this can't happen. Whoever changes the dealing should add a check over all parts, such as `uncovered` in `assign.py`.

## 6. Recommendation

1. **Keep the assignment in turn.** Its moves are harmless while each run starts from nothing.
2. **Take a rule by name if results of a group are ever kept between runs.** Then a study that moves would lose its stored result, unless the store is shared by both jobs.
3. **If the check should get faster, look elsewhere first.** The audit is the longest part in half of the runs. And each of the three parts checks the same 66 sources one after another, which is about 290 seconds of each job. `Controls.agda` alone needs about two minutes. Checking independent sources at the same time could save more than any assignment. I haven't tried that.

There is nothing for Tim to decide, unless they want point 3 as a step of its own.

## 7. Limits

- **One machine, one run for each time.** Only differences well over 25 seconds count. The machine is a virtual one, and I can't see its neighbours.
- **The estimates assume** that a group's seconds don't depend on its neighbours. For the runs of whole jobs, the sources' time and the model's time for the groups together came within 3% of the clock.
- **The inserted study is a copy.** A real one may cost much less or more: today's groups need from 4 to 133 seconds.
- **The estimates for `699aec0`** use the seconds measured on `597b1c5`.
- **`time` works around a fault of bash 5.2,** which can print four seconds as `3.:00`. That stopped one run, which I repeated.
- The script and the workflow are unchanged. GitHub's times come from ordinary runs, and none was started for this study.
- **On GitHub I have no comparison of the two rules**, only the jobs as they are. The 32 seconds assume that work moves between the jobs without loss.

## 8. Replay

```sh
python3 agda/caf6/replay.py verify                    # model against script, half a minute
python3 agda/caf6/replay.py insert                    # three insertions and the estimates, two minutes
python3 agda/caf6/replay.py cases                     # the faults, two minutes, needs Nix
python3 agda/caf6/replay.py time LOG studies1         # one job with a clock, ten minutes
```

`--from <revision>` takes another commit. `insert` needs a cost for each study, so new studies need new `time` runs and `cost`.
