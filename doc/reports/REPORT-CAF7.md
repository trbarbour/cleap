# Report: step CAF7 (checking independent Agda sources at the same time)

25 December 2026 · Claude for Timothy Barbour · Brief [CAF7](../TASK-AGDA-CA19.md#caf7) · Trace [`doc/trace/CAF7.md`](../trace/CAF7.md) · Base `c353322` (PR 652) · Everything is under [`agda/caf7/`](../../agda/caf7/)

## 1. Answer

**It can be done with the same verdict, and it makes both study jobs about two minutes shorter.** Two workers check the 66 shared sources in 156 seconds instead of 289. They leave the same interface files, byte for byte.

**I don't recommend adopting it alone.** The whole check waits for its longest job, and in about half of GitHub's runs that is the audit gate, which this can't shorten. On average the check would end about 45 seconds earlier, of 11 minutes, and in 32 of 62 runs not at all.

| Here, 4 cores | Now | With two workers |
| --- | ---: | ---: |
| The shared sources, median of 3 rounds | 289 s | 156 s |
| Whole job `studies2`, one run | 617 s | 481 s |
| Whole job `studies1`, one run | 600 s | 485 s |
| Whole job `roots`, the audit, one run | 752 s | the same |

**It becomes worth having if the audit is made shorter too.** By an estimate the two together would end the check about two and a half minutes earlier (section 6). The runner isn't installed, and no check was changed.

## 2. The shared work

Each of the jobs `modules`, `studies1` and `studies2` starts by checking all 66 files under `agda/src`, one after another in the order of their names. The study jobs do nothing else meanwhile.

- One by one, after what they import, they need 272 seconds together ([`one-by-one.tsv`](../../agda/caf7/recorded/one-by-one.tsv)).
- **One chain of 15 sources needs 134 seconds.** It ends in `Coverage` and holds most of the proofs about the lifter. No number of workers can beat it, so a third or fourth worker is of little use.

`Controls`, which seems to take two minutes today, only comes early in the alphabet and pays for what it imports.

## 3. The runner

[`runner.py`](../../agda/caf7/runner.py) gives each worker a tree of its own, with a copy of the sources. One run of Agda checks one source, once everything that it imports has been accepted. Before the run, the worker gets copies of exactly those interfaces and no others. The longest chain, by the size of the files, goes first.

**Three rules keep the verdict the same:**

1. **Agda must say that it checked this source and nothing else.** So the runner's own reading of the imports needn't be trusted. If it overlooked one, or an interface were stale, Agda would check that module again and say so. The runner then gives no verdict. If sources seem to import each other, Agda decides about each of them.
2. **Every source that a fresh listing finds must be accepted.** A source that was never checked means no verdict.
3. **A failure stops only what depends on it.** The rest is still checked. So the set of failures, and the report in the order of names, don't depend on who finished first.

Exit 0 is acceptance, 1 a refused source, and 2 no verdict. Interfaces are handed over only with exit 0.

## 4. The same verdict

**On the study as it is**, all nine timed runs left the same interfaces, whether one after another, with two workers or with four. The study jobs that then used them ended with the same result as now: 400 and 386 files of clients and refusals as expected. The options and warnings are those of the same library file.

**With a fault**, 17 cases on a small study, each under four schedules with random delays, against the real script where it can have the fault ([`cases.txt`](../../agda/caf7/recorded/cases.txt)):

| Fault | Exit | Report |
| --- | ---: | --- |
| A false statement, below other sources | 1 | Names it, and lists what wasn't checked because of it |
| Two false statements | 1 | Both, in the order of names |
| A warning; a missing import; two sources that import each other | 1 | Names the source, with Agda's error |
| No `--safe` on the first line | 1 | Names the source. Those that import it are still checked if Agda accepts it |
| The same, and a false statement too | 1 | Both faults, and what wasn't checked because of it |
| An old interface lies in the study, and its source is wrong now | 1 | It is never read |
| A worker is killed | 2 | "Agda was killed" |
| The runner loses a source, imported or not | 2 | "was never checked" |
| The runner overlooks an import | 2 | Agda checked it again |
| The runner sees a cycle of imports where there is none | 2 | Agda accepts the source |
| A worker is given an old interface | 2 | Agda checked it again |
| A worker already has an interface of the source itself | 2 | Agda checked nothing |
| An interface is gone when it is fetched | 2 | Names the source |

- **The report was the same in all four schedules**, in every case.
- **For the faults that the script can have, the exit code is the same and the last line names the same source.** The script stops at the first name that fails, which can be a source that only imports the wrong one. The runner prints that line too, and says besides where the fault is.
- **On the whole study**, with a false statement in `Meaning.Narrow`, the script says `src/Controls.agda is not accepted`. The runner says the same and names `Meaning.Narrow` with Agda's error, after checking the 42 sources that don't need it ([`broken.txt`](../../agda/caf7/recorded/broken.txt)).

**Codex's review found two faults in the first version.** A source without `--safe` stopped the sources that import it, so the last line could name another source than the script does. And imports within nested comments could make a cycle that isn't there, which the runner refused without asking Agda. Both are corrected, with cases of their own. The time was measured before that. The corrected runner reads the same imports from all 66 sources, and leaves the same interfaces.

Refusals are not affected. They are checked by the groups afterwards, as before.

## 5. Time and memory

Three rounds, in changing order, after a warm-up, with nothing else running ([`sources.tsv`](../../agda/caf7/recorded/sources.tsv)):

| The 66 sources | One after another | Two workers | Four workers |
| --- | ---: | ---: | ---: |
| Time, median | 289 s | 156 s | 147 s |
| Time, range | 289 to 295 s | 150 to 164 s | 145 to 160 s |
| Processor time, median | 289 s | 294 s | 298 s |
| Most memory of all Agdas together | 2.0 GB | 3.1 to 3.5 GB | 3.7 GB |
| Sources checked again | 0 | 0 | 0 |

- **Two workers are enough.** Four save about 9 seconds more.
- **Memory** is the sum of resident memory, read ten times a second, so a short peak can be missed. It is far below the 16 GB of this machine.
- **No worker failed** in these runs.
- **Whole jobs:** one run each way. The savings, 136 and 115 seconds, agree with the sources' own. In CAF6 the same work varied by up to 50 seconds between runs, so the difference between the two savings means nothing.

## 6. What it would do to the whole check

I took the 62 runs on GitHub that CAF6 recorded, and shortened the three jobs that check the sources by 120 seconds each. **This is a prediction.** The runner hasn't run on GitHub, and its machines may gain more or less.

| | The check ends after, mean |
| --- | ---: |
| As it was | 651 s |
| With the runner | about 606 s |
| With the audit split into two jobs, and no runner | about 607 s |
| With both | about 498 s |

If the runner saved 60 or 150 seconds instead, the gain in the second row would be 28 or 49 seconds.

**Why the runner can't help the audit.** The audit takes its evidence from one run of Agda, and refuses every interface that this run didn't make itself. Interfaces from workers are what that rule excludes. Relaxing it would weaken a guarantee, and I don't propose it.

**The audit could be split without that**, into two jobs with half of the roots each. Each would still check for itself everything that its roots reach. The third and fourth rows assume the time that CAF6 measured for about half of the roots, two thirds of the whole. How the two halves are judged together isn't designed or tried.

## 7. Recommendation

1. **Leave CI as it is for now.** A gain of 45 seconds on average doesn't pay for a new part in every check.
2. **If a faster Agda check is wanted, study the split of the audit first.** It is the part without which nothing else shows. Then adopt the runner with it, with two workers.
3. **At adoption,** the runner needs Python in the pinned toolchain, and its fault cases belong into CI. For the trial it used the machine's own Python.

No decision is needed from Tim now. Changing the audit's jobs would be one.

## 8. Limits

- **One machine.** Three rounds for the sources, one run for each whole job.
- **The runner trusts Agda's account of what it checked,** as the audit does. It doesn't defend against an interface forged to look current.
- **It is written for `agda/src`,** where no two files can have one module name. The groups of clients keep their present way.
- **`modules` wasn't timed as a whole.** It isn't the longest job in any of the 62 runs.
- **Agda 2.8.0.2 has no option for this.** I looked at its help text only.

## 9. Replay

```sh
python3 agda/caf7/trial.py cases                       # the faults, two minutes
python3 agda/caf7/trial.py broken                      # the whole study with a fault, two minutes
python3 agda/caf7/trial.py sources 3 LOG               # the timed rounds, half an hour
python3 agda/caf7/trial.py whole LOG two studies2      # one whole job with the runner, `now` without
```

They need Nix, and work on copies of `HEAD`.
