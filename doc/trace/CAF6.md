# Step CAF6: what a new study costs the Agda check (25 December)

Source: `doc/TASK-AGDA-AFTER-559.md`, CAF6 and its common acceptance; `doc/REVIEW-AGDA-AFTER-559.md`. Report `doc/reports/REPORT-CAF6.md`. Built on main `597b1c5`, and compared on the brief's `699aec0` too: the coordinator asked for the present state, since the audit gate and twenty studies had been added.

## Predictions, written before any clock was read

1. Rechecked work is the same for every assignment, since each group has a copy of its own. **Right.**
2. More than half of the modules that the study jobs check are checked again there. **Right by count** (885 against 651 roots). By time it is about 28%.
3. A new group early in the order moves about all later groups, and the longer job gets longer by less than 10%. **Right** (56 of 57; 2% by the model).
4. A hash of the name balances worse than alternation. **Right** (15% against 5%).
5. Part `roots` takes longer than either study job, so balance doesn't shorten the whole check. **Right here** (748 s against 626 s), **wrong on GitHub**: in 30 of 62 runs a study job was the longest. The report said otherwise until this step's own pull request ran.

## Requirements

| Requirement of the brief | Met by | Checked by |
| --- | --- | --- |
| Discovery, ordering and assignment reconstructed | `assign.discover`, `in_order`, `alternate`; `replay.started` for the order of bash | `replay.py verify`, 16 of 16 |
| Against the actual script on a disposable tree | `replay.run` with a stand-in for Agda | The same |
| A manifest of accepted and refused coverage by group and job | `recorded/manifest.tsv` | `verify` compares its rule with the files that the script checked |
| Modules checked again accounted for apart | `assign.again`, `recorded/cost.tsv` | `replay.py needs`, 57 of 57 against Agda's own account |
| Each root counted once | `assign.discover`; `assign.uncovered` over all jobs | `verify`, `insert` |
| A private group at the beginning, middle and end | `replay.insert` | `insert`, 30 of 30 on each commit |
| One deterministic alternative that keeps groups stable | `assign.by_name` | No directory moves, by the script |
| What moves, coverage, imbalance, repeated work | Report, sections 3 and 4 | `insert` |
| Missing refusal, duplicate group, empty group, one name on both sides | `replay.CASES` | `cases`, 25 of 25, with the pinned Agda |
| Expected diagnostics kept | The script's own `refused`, unchanged | Four of the cases |
| Estimates apart from wall time | Report, sections 3 and 4 | `recorded/times.txt` holds the clock's times |
| A recommendation, with a reason | Report, section 6 | |

No Agda module, no assumption and no audited root is added. The runs of `modules`, `studies1`, `studies2` and the audit in `recorded/times.txt` are the clean check of those parts at `597b1c5`. The other four parts passed on this step's own tree, and so did the inventory's gate.

## A third study job (26 December, a change of its own)

The coordinator chose it on 26 December, after the audit was split (PR 785) and the study jobs had become the longest.

| Requirement | Met by | Checked by |
| --- | --- | --- |
| Stay clear of the limit of 30 minutes. In 25 runs of 26 December the two jobs had medians of about 926 and 865 seconds, and the slowest took 1,247 | `STUDIES` in `agda/scripts/check.sh` has a third part, and so has the matrix in `ci.yml` | The times of the change's own run |
| The same files are checked, each by exactly one job | `deal` gives each group one part, from the names alone | On the tree of `b2da52df`: 1,239 files, each once, before and after |
| No group goes to a part that nobody runs | `deal` refuses a part that isn't in `PARTS`; the policy's self-test holds `PARTS` to CI's list | A fourth name in `STUDIES`: refused. CI's list without `studies3`: refused |

The model in `agda/caf6/` stays as it was, with two jobs. It replays commits up to `b2da52df`.

## Five study jobs (27 December, a change of its own)

The integrator asked for more room, because about twenty Agda changes wait and a landing at 23:26 UTC took 1,185, 1,158 and 931 seconds.

| Requirement | Met by | Checked by |
| --- | --- | --- |
| Stay clear of the limit of 30 minutes while the waiting studies land. A job spends about 290 seconds on the toolchain and the sources whatever its share, and the groups of all jobs together took about 2,370 | `STUDIES` in `agda/scripts/check.sh` has five parts, and so has the matrix in `ci.yml`. That gives about 760 seconds for a job, and about 920 after forty more studies of 20 seconds | The times of the change's own run |
| Enough runners | Two jobs more for each run with Agda changes | In the runs since 18:00 UTC on 26 December GitHub ran up to 40 jobs at once, and half of them waited 7 seconds or less |
| Enough memory for four groups at once on a machine of 16 GB | The dealing | From CAF13's measurements: the four largest groups of one job come to at most 12.4 GB, in `studies2`. With three jobs it was 11.6 GB |
| The same files are checked, each by exactly one job, and no part is left out | `deal`, and the policy's self-test, both as before | On the tree of `e5802be8`: 1,658 files, each once, before and after. A sixth name in `STUDIES`: refused. CI's list without `studies5`: refused |
| A part that fails still fails the check | The script's end, whose loop runs each study outside any condition | With stubs for the parts: when `modules`, `studies4` or `clients` fails, the script ends with 1 and never says that it passed |

The end of the script now goes through `STUDIES` instead of naming each part. A sixth job needs its name in `STUDIES`, `PARTS` and the matrix, and its function.

## Six study jobs (27 December, a change of its own)

CAF16 measured the five jobs (`doc/reports/REPORT-CAF16.md`, PR 1151). The slowest one took 1,256 seconds at the median once the study had 2,100 files, and up to 1,419 of the 1,800 allowed. The coordinator asked to have a sixth one ready for when the study passes about 2,400 files. It had 2,250 at `a285efb5`. The integrator chose to land it at once, because the queue was empty and the next round's studies would fill it.

| Requirement | Met by | Checked by |
| --- | --- | --- |
| Stay clear of the limit of 30 minutes, which stays as it is | `STUDIES` in `agda/scripts/check.sh` has six parts, and so has the matrix in `ci.yml`. By CAF16's replay the slowest job then takes 992 seconds at the median instead of 1,104, on the runs of that day | The times of the change's own run |
| What it costs in machines | One job more for each run with Agda changes, about 260 seconds of setup. GitHub ran at most 40 of our jobs at once | CAF16's replay of 76 runs, six jobs against five. The median run is 102 seconds shorter, and the slowest tenth takes 124 longer (1,711 instead of 1,587). A job waits 6 seconds longer for a machine on average. The other runs of those hours take 1 second longer on average |
| Enough memory for four groups at once on a machine of 16 GB | The dealing | The four largest groups of one job come to at least 9.3 GB, in `studies4`, by CAF12's measurements. With five jobs it is 10.5 GB. Newer groups aren't measured |
| The same files are checked, each by exactly one job, and no part is left out | `deal`, and the policy's self-test, both as before | On the tree of `a285efb5`, with the script's own functions: 2,250 files, each once. CI's list without `studies6`: refused |
| A part that fails still fails the check | The script's end, as before | With stubs for the parts: when `modules`, `studies6` or `clients` fails, the script ends with 1 and never says that it passed |

## Seven study jobs (28 December, a change of its own)

CAF18 measured the six jobs (`doc/reports/REPORT-CAF18.md`). The study has 2,496 files and grew by about 28 an hour on the evening of 27 December. By CAF18's estimate 3% of the runs would have a job at the limit at 2,900 files, and 14% at 3,100. The coordinator chose to add a seventh job now, on these conditions: only the split changes, every file is still checked exactly once, and no time limit, check or guarantee changes.

| Requirement | Met by | Checked by |
| --- | --- | --- |
| Stay clear of the limit of 30 minutes, which stays as it is | `STUDIES` in `agda/scripts/check.sh` has seven parts, and so has the matrix in `ci.yml`. By CAF18's estimate the longest job then takes at most 1,309 seconds in nine tenths of the runs at 2,496 files, instead of 1,460, and at 2,900 no run comes to the limit | The times of the change's own run |
| What it costs in machines | One job more for each run with Agda changes, about 260 seconds of setup. GitHub ran at most 40 of our jobs at once, so crowded hours may get slower | Not measured for seven. CAF16's replay had such a cost for the sixth |
| Enough memory for four groups at once on a machine of 16 GB | The dealing | The four largest measured groups of one job come to 6.9 GB at the most, in `studies2`, by CAF12's measurements of modules. With six jobs it is 8.8 GB. Nearly half of the groups are newer and aren't measured, so these are lower bounds |
| The same files are checked, each by exactly one job, and no part is left out | `deal`, and the policy's self-test, both as before | With the script's own functions on `b7822c4c`: 2,566 files with those of `modules`, each once, the same files as with six jobs. CI's list without `studies7`: refused |
| A part that fails still fails the check | The script's end, as before | With stubs for the parts: when `modules`, `studies7` or `clients` fails, the script ends with 1 and never says that it passed |

A share of `agda-roots` decided when the run ended in a quarter of CAF18's runs, and more study jobs don't shorten those.

## Eight study jobs (28 December, a change of its own)

CAF19 (`doc/reports/REPORT-CAF19.md`) advised to wait until 3,000 files. Its records had no machine as slow as one that a landing got the same afternoon: in run 52337577446 `studies6` took 1,700 of the 1,800 seconds. That job had 366 files, fewer than before. Its machine needed 366 seconds for the sources that every study job checks first. The slowest of the 1,166 other recorded study jobs needed 327. So it was the machine, not the share.

With that run and ten others since, CAF19's estimate changes (119 runs, the limits in brackets hold in 95 of 100 draws of the runs):

| Files | Seven jobs: runs with a job at the limit | Eight jobs |
| ---: | ---: | ---: |
| 2,682 | 0% | 0% |
| 2,900 | 1% (0% to 4%) | 0% |
| 3,000 | 2% (0% to 5%) | 0% (0% to 2%) |
| 3,200 | 5% (1% to 15%) | 1% (0% to 6%) |

`main` has 2,682 files, and about twelve packages of the current round are still to come. The coordinator (a Claude session, not Tim) chose the eighth job now, on the same conditions as the seventh. One such machine is a small sample: how often one comes isn't known.

| Requirement | Met by | Checked by |
| --- | --- | --- |
| Stay clear of the limit of 30 minutes, which stays as it is | `STUDIES` in `agda/scripts/check.sh` has eight parts, and so has the matrix in `ci.yml` | The estimate above, and the times of the change's own run |
| What it costs in machines | One job more for each run with Agda changes, about 260 seconds of setup | Not measured for eight. GitHub ran at most 40 of our jobs at once, so crowded hours may get slower |
| Enough memory for four groups at once on a machine of 16 GB | The dealing | The four largest measured groups of one job come to 7.9 GB at the most, in `studies8`, by CAF12's measurements of modules. With seven jobs it is 6.9 GB. Half of the groups are newer and aren't measured, so these are lower bounds |
| The same files are checked, each by exactly one job, and no part is left out | `deal`, and the policy's self-test, both as before | With the script's own functions on `29d8d433`: 2,752 files with those of `modules`, each once, the same files as with seven jobs. CI's list without `studies8`: refused |
| A part that fails still fails the check | The script's end, as before | With stubs for the parts: when `modules`, `studies8` or `clients` fails, the script ends with 1 and never says that it passed |

## Nine study jobs (29 December, a change of its own)

CAF20 observed the eight jobs (`doc/reports/REPORT-CAF20.md`). The longest study job got no shorter than with seven. The directories are dealt in turn, by name, and each of the last eight rounds added twenty, A to T. With eight jobs, each letter of a round goes to one of the same two jobs. `studies7` gets 22% more work than the average job, and on equal machines it was the longest in all 12 runs. With nine jobs a letter goes round the jobs. The estimate above for eight jobs assumed that the work is shared evenly, and was too good. The coordinator (a Claude session, not Tim) chose the ninth job, by a rule for the replay that is in the table.

CAF20's replay, with today's directories and with more, in seconds:

| Files | Longest job, median: eight jobs, nine | Nine tenths of the runs: eight, nine | Runs with a job at the limit: eight, nine |
| ---: | ---: | ---: | ---: |
| 2,804 | 1,287, 1,169 | 1,454, 1,252 | 0.1%, 0% |
| 2,959 | 1,370, 1,250 | 1,542, 1,342 | 0.3%, 0% |
| 3,246 | 1,523, 1,384 | 1,719, 1,484 | 3.0%, 0.4% |

| Requirement | Met by | Checked by |
| --- | --- | --- |
| Stay clear of the limit of 30 minutes, which stays as it is | `STUDIES` in `agda/scripts/check.sh` has nine parts, and so has the matrix in `ci.yml` | The replay above, and the times of the change's own run |
| Work that is shared evenly, also when directories are added | Nine has no divisor in common with twenty, so a letter's directories go round all jobs. Don't choose eight, ten or twelve. If rounds get 9 or 18 directories, look again | CAF20: while 57 directories are added, the longest job stays at 1.04 to 1.10 times the mean, with eight at 1.19 to 1.26. With rounds of 10 to 20 directories nine stay at 1.04 to 1.15 |
| Eight jobs with a better dealing, if that comes within about 5% of nine (the coordinator's rule) | Not met, so the ninth job. No other dealing without a kept file is sturdier with nine: a later start after each pass, there and back, a hash of the name, files, bytes, bytes with imports | CAF20 `sturdy`: eight are 7.7% longer even with the true times of all directories |
| What it costs in machines | One job more for each run with Agda changes, about 270 seconds | Not measured for nine. GitHub ran at most 40 of our jobs at once, so crowded hours may get slower |
| Enough memory for four groups at once on a machine of 16 GB | The dealing | The four largest measured groups of one job come to 8.2 GB at the most, in `studies5`, by CAF12's measurements of modules. With eight jobs it is 7.9 GB. More than half of the groups are newer and aren't measured, so these are lower bounds |
| The same files are checked, each by exactly one job, and no part is left out | `deal`, and the policy's self-test, both as before | With the script's own functions on `edd93077`: 2,874 files with those of `modules`, each once, the same files as with eight jobs. CI's list without `studies9`: refused |
| A part that fails still fails the check | The script's end, as before | With stubs for the parts: when `modules`, `studies9` or `clients` fails, the script ends with 1 and never says that it passed |

## Eleven study jobs (29 December, a change of its own)

CAF21 observed the nine jobs (`doc/reports/REPORT-CAF21.md`, PR 1482). In 51 runs the longest study job took 1,546 seconds at the most, and a new look was due when one passes 1,600. The same evening three did, on up to 3,073 files: 1,612 seconds in `studies4` of run 52625595874, 1,609 in `studies4` of run 52628399444 and 1,602 in `studies8` of run 52634127006. All three had slow machines, which needed 294, 305 and 298 seconds for the sources, where 219 is the median. A slow machine of that kind comes up every few runs, so the room has to be enough for it. The coordinator (a Claude session, not Tim) then chose this change.

**The first run of this change showed a mistake in the replay.** Its longest study job took 1,186 seconds. But `studies10` took 1,076 on a fast machine, 1.32 times what CAF21's replay said. The reason is the directory CA25Q. It needs about 470 seconds, more than twice as long as any other, and nearly all of that is one Agda process that prints nothing. The logs of CI don't show how long that lasts, so CAF20 and CAF21 had taken it for 70 seconds. In CAF21's local run its processes were watched, which gives the true time of each directory.

**One proof caused it**, `same-answers` in `clients/CA25Q/Controls.agda`: 309 of the module's 315 seconds (`agda --profile=definitions`). To compare its two sides Agda computed with the example program. Now the same is proved for any program first (`same-for-any`), and `same-answers` applies it to the example. Its statement is unchanged, and the module takes 6 seconds.

The replay again, with the true times of the directories, for the 3,073 files of `81f6c2a6d`, on the machines of that evening, in seconds:

| | Longest job, median | Nine tenths of the runs | Runs with a job of 1,600 or more |
| --- | ---: | ---: | ---: |
| Nine jobs, before | 1,400 | 1,535 | 3.4% |
| Nine jobs, with the faster proof | 1,382 | 1,511 | 2.3% |
| Eleven jobs alone | 1,267 | 1,403 | 0.3% |
| Eleven jobs, with the faster proof | 1,220 | 1,328 | 0.1% |

The eleven runs with nine jobs on 3,032 to 3,081 files had a median of 1,395 and 1,612 at the most.

| Requirement | Met by | Checked by |
| --- | --- | --- |
| Stay clear of the limit of 30 minutes, which stays as it is | `STUDIES` in `agda/scripts/check.sh` has eleven parts, and so has the matrix in `ci.yml` | The replay above, and the times of the change's own runs |
| Work that is shared evenly, also when directories are added | Eleven has no divisor in common with twenty, the directories of a round. Ten and twelve have. If rounds get 11 or 22 directories, look again | CAF21 `room`: while 57 directories are added, the longest job is 1.07 to 1.10 times the mean at the sizes looked at. With the true times and the faster proof it is 1.14 times the mean |
| What it costs in machines | Two jobs more for each run with Agda changes, each about 270 seconds for the toolchain and the sources | An estimate. GitHub ran at most 40 of our jobs at once, so crowded hours may get slower |
| Enough memory for four groups at once on a machine of 16 GB | The dealing | CAF21 measured all 342 directories of `792233c3`. The four largest of one job come to 12.1 GB at the most, in any order. With nine jobs it is 12.4 GB |
| The same files are checked, each by exactly one job, and no part is left out | `deal`, and the policy's self-test, both as before | With the script's own functions on `81f6c2a6d`: 3,143 files with those of `modules`, each once, the same files as with nine jobs. CI's list without `studies11`: refused |
| The faster proof proves the same | `same-for-any` in `clients/CA25Q/Controls.agda`; the statement of `same-answers` is untouched | All four modules of CA25Q are accepted, its three refused programs are refused as expected, and `agda/caf2/run.sh roots` accepts the changed root |
| A part that fails still fails the check | The script's end, as before | With stubs for the parts: when `modules`, `studies10`, `studies11` or `clients` fails, the script ends with 1 and never says that it passed |

`agda-roots` gets no help from this. One of its two shares ended 19 of CAF21's 36 runs.

## Fourteen study jobs (31 December, CAF23, a change of its own)

`main` has 3,431 study files on 31 December, above CAF22's mark of 3,400. No study job of the 71 runs since CAF22 reached 1,600 seconds, but the longest of the 15 runs with more than 3,300 files took 1,469 in the median and 1,554 at the most. The coordinator (a Claude session, not Tim) chose to make room before the next round's packages.

CAF23's replay, on the machines of these runs, in seconds. A round adds twenty directories to the base `001d8780`:

| Rounds | Longest job, median: eleven, thirteen, fourteen | Nine tenths of the runs | Runs with a job of 1,600 or more |
| ---: | ---: | ---: | ---: |
| 0 | 1,283, 1,164, 1,116 | 1,400, 1,275, 1,216 | 0.6%, 0%, 0% |
| 1 | 1,371, 1,242, 1,190 | 1,498, 1,362, 1,298 | 2.7%, 0.3%, 0% |
| 2 | 1,462, 1,325, 1,264 | 1,595, 1,449, 1,378 | 9.4%, 1.3%, 0.3% |

`main` is about one round after that base, so the replay is some 7% too good.

| Requirement | Met by | Checked by |
| --- | --- | --- |
| Stay clear of the limit of 30 minutes, which stays as it is | `STUDIES` in `agda/scripts/check.sh` has fourteen parts, and so has the matrix in `ci.yml` | The replay above. The times of the change's own run are still to come |
| Work that is shared evenly, also when directories are added | Fourteen shares only the factor 2 with twenty, the directories of a round, so a letter comes back to the same job after seven rounds | The replay deals the real names in the script's order, and the twenty of each later round |
| What it costs in machines | Three jobs more for each run with Agda changes, each about 5 minutes for the toolchain and the sources. A run then has 22 long jobs side by side, with the three shares of the roots | GitHub ran at most 40 of our jobs at once. One run fits. When two start together, four jobs wait some minutes. A simulation has them end after 19 and 22 minutes, after 19 both with eleven study jobs, and after 25 with two shares of the roots |
| Enough memory for four groups at once on a machine of 16 GB | The dealing | The four largest measured groups of one job come to 11.5 GB at the most, in `studies5`. 38 newer groups aren't measured, so this is a lower bound |
| The same files are checked, each by exactly one job, and no part is left out | `deal`, and the policy's self-test, both as before | With the script's own functions: 3,528 files with those of `modules`, each once, the same files as with eleven jobs. CI's list without `studies14`: refused |
| A part that fails still fails the check | The script's end, as before | With stubs for the parts: when `studies12` or `studies14` fails, the script ends with 1 and never says that it passed |

## Seventeen study jobs (2 January 2027, after CAF25, a change of its own)

`main` has 3,766 study files. In 34 runs from 1 January 03:37 to 2 January 00:35 UTC, with 3,637 to 3,766 files, the longest study job took 1,444 seconds in the median and 1,573 at the most, of 1,800. CAF24 had set the next look at 3,900 files or 1,600 seconds. The coordinator (a Claude session, not Tim) chose to make room now, before the next round's packages.

CAF22's model, with the machines and errors of the 27 of these runs that have 3,640 files or more, in seconds. The first row is `main` with all twenty packages of CA38. A machine that took 405 seconds for the sources is left out (one of 378), since its job ended in ordinary time:

| Rounds more | Longest job, median: fourteen, sixteen, seventeen, eighteen | Nine tenths of the runs | Runs with a job of 1,600 or more |
| ---: | ---: | ---: | ---: |
| 0 | 1,412, 1,306, 1,272, 1,234 | 1,506, 1,394, 1,371, 1,319 | 0.7%, 0%, 0%, 0% |
| 1 | 1,493, 1,376, 1,335, 1,297 | 1,590, 1,471, 1,441, 1,386 | 7.9%, 0.3%, 0.2%, 0% |
| 2 | 1,567, 1,437, 1,402, 1,355 | 1,668, 1,530, 1,521, 1,448 | 33%, 1.6%, 2.3%, 0.1% |

| Requirement | Met by | Checked by |
| --- | --- | --- |
| Stay clear of the limit of 30 minutes, which stays as it is | `STUDIES` in `agda/scripts/check.sh` has seventeen parts, and so has the matrix in `ci.yml` | The calculation above. The times of the change's own run are still to come |
| Work that is shared evenly, also when directories are added | Seventeen shares no factor with twenty, the directories of a round | The calculation deals the real names in the script's order, and the twenty of each later round |
| What it costs in machines | Three jobs more for each run with Agda changes, and one more share of the roots (`CAF8.md`). A run then has 26 Agda jobs side by side, 22 before, of the 40 jobs that GitHub runs for us. Five of them are short | Two runs at once ask for 52, so 12 wait until short ones have ended. Before, 4 of 44 did. Eighteen study jobs would gain 40 seconds more and add another |
| The same files are checked, each by exactly one job, and no part is left out | `deal`, and the policy's self-test, both as before | With the script's own functions: 3,836 files with those of `modules`, each once, the same files as with fourteen jobs |
| A part that fails still fails the check | The script's end, as before | With stubs for the parts: when `studies15`, `studies16` or `studies17` fails, the script ends with 1 and never says that it passed |
