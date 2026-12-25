# Report: step I37 (which work dominates a warm Lean landing)

25 December 2026 · Claude for Timothy Barbour · Brief: "I37" in `doc/TASK-LEAN-AFTER-554.md` · Scripts and data `scripts/i37/` · Trace `doc/trace/I37.md` · Base: main `699aec0`

## 1. Answer

**The build job and then the longest group of self-tests decide.** For the 22 warm landings of Lean code under today's layout the checks took 490 s at the median. Their longest chain was always `changes`, `build`, one group of self-tests, `all green`. The audit, the coverage check and the import checks were never on it.

**The one opportunity I measured needs no reuse of a verdict.** The build job spends about 77 s on work that its next step deletes. It runs `lake build -o`, to learn which entries of the store are live. Since the port to Lean 4.36.0 that option packs the outputs of every module into an archive, 900 of them, also when nothing is compiled. The pruning step then drops the archives.

| The same build, nothing compiled | with `-o` | without |
| --- | --- | --- |
| CI: the build step; a check job that unpacks and replays it | 84 s (69 to 102) | 5 s (2 to 12) |
| My machine with 4 cores, twice in turn | 94 s, 93 s | 0.6 s, 0.6 s |
| CI before the port (landings of 22 December) | 3 to 11 s | |

- **What it would save:** 72 s of a landing's checks at the median (50 to 97), about 15%. No check is dropped, and no check's input changes.
- **How to get the same list without it:** the input hashes stand in the trace files that Lake writes for every target. On the base commit both ways gave the same 1,146 keys, and the pruner left the same 4,240 files.
- **What it needs:** a change to the build job in `ci.yml` and `shadow.yml`, and to what `prune-lake-cache.py` reads. This step may not edit CI, so nothing is changed. Section 6 says what such a package would have to show.

**Reusing earlier verdicts saves much less than it seems.** The self-test with the smallest inputs could have reused its verdict in 64 of 66 landings, and it runs for 88 s. The most that would have saved is 0 s at the median, because another group of self-tests ends last (section 5).

## 2. Data and model

`landings.json.gz` holds what GitHub recorded of the 136 landings after `3b80f15` (24 December, 00:00 UTC) up to the base: each job's creation, start and end, each step's times, and from the logs of the Lean jobs the time of each command, compiled module and self-test. The selection times come from the queue's own logs. `snapshot.py` wrote it once, from finished runs only.

`landing_path.py` makes a graph of each run. A job is ready when the last job it needs has ended, then waits for a runner, then runs its steps in order. The model gives back the recorded end of every job, which it asserts. A stage's saving is the end of the run less its end with that stage at 0 s, with the observed waits for runners kept.

What the figures can't say:

- GitHub gives whole seconds.
- Two landings (510 and 542) are left out, since a job was run again.
- Inside the build step, modules compile side by side. Compiling is split by the times at which modules were reported and how long each took. For the audit's modules the saving has two bounds: the time in which nothing else compiled, and the time in which any of them did.
- A saving is a bound from above on what reuse could give, since looking up and checking an old verdict costs time too.
- Early builds, the choice of the next change (I34) and compiler settings (I32) are outside this step.

## 3. The routes

Seconds, median (range):

| Route | Landings | Selected to run created | Checks | Verdict to merge | Last job before the verdict |
| --- | --- | --- | --- | --- | --- |
| Lean only | 56 | 36 (21 to 762) | 514 (378 to 1326) | 48 (27 to 253) | a group of self-tests, always |
| Lean and Agda | 10 | 36 (23 to 226) | 512 (401 to 701) | 56 (29 to 465) | a part of the Agda study in 8, self-tests in 2 |
| Agda only | 47 | 32 (21 to 449) | 443 (372 to 937) | 44 (21 to 136) | a part of the Agda study, always |
| Documentation | 21 | not in the log | 47 (40 to 67) | 41 (10 to 1119) | the source checks, always |

The first column of times has only the landings whose selection the queue logged before their run began. The long ones include restarts of the queue.

Where the time of the longest chain goes, mean seconds:

| Stage | Lean only, all 56 | Lean only, the 22 of section 4 | Lean and Agda | Agda only | Documentation |
| --- | --- | --- | --- | --- | --- |
| Waiting for a runner | 34 | 31 | 24 | 25 | 18 |
| Checkout and job overhead | 23 | 23 | 15 | 15 | 10 |
| Installing the toolchain | 34 | 35 | 8 | 2 | 0 |
| Fetching the build | 43 | 40 | 8 | 0 | 0 |
| Build step while nothing compiles | 71 | 76 | 14 | 0 | 0 |
| Compiling the change | 84 | 18 | 0 | 0 | 0 |
| Compiling the audit's modules, alone | 50 | 67 | 0 | 0 | 0 |
| Packing and storing the build | 17 | 19 | 2 | 0 | 0 |
| Self-tests of the checks | 207 | 173 | 52 | 0 | 0 |
| Source checks | 0 | 0 | 0 | 0 | 22 |
| Agda study | 0 | 0 | 408 | 422 | 0 |

The final verdict takes under a second of its own.

## 4. The most that each repeated stage could save

The 22 landings of Lean code alone since the self-tests run in four groups, with at most 40 modules of the change's own compiled. Two colder ones (506 and 524) are left out. Seconds, median (range). In the middle columns, 7 landings compiled nothing, since an early build or an unchanged tree had served them, and 15 compiled something.

| Without this stage | All 22 | Nothing compiled | Something compiled | Machine minutes |
| --- | --- | --- | --- | --- |
| Self-tests of the checks | 106 (72 to 142) | 104 | 108 | 10.0 |
| Compiling the audit's modules | 86 (0 to 116) | 0 | 101 | 1.4 |
| **Build step while nothing compiles** | **77 (55 to 102)** | **84** | **71** | **1.3** |
| Fetching the build | 37 (19 to 69) | 42 | 30 | 2.4 |
| Installing the toolchain | 34 (25 to 48) | 45 | 34 | 1.9 |
| Waiting for a runner | 30 (23 to 43) | 27 | 30 | |
| Checkout and job overhead | 22 (18 to 26) | 22 | 23 | 0.9 |
| Packing and storing the build | 19 (12 to 27) | 14 | 21 | 0.3 |
| Compiling the change | 13 (0 to 76) | 0 | 24 | 0.2 |
| Audit; coverage; inventory and import checks; source checks | 0 each | 0 | 0 | 0.2; 1.1; 0.7; 0.4 |

- **The savings don't add up.** The self-tests hold 173 s of the chain and save at most 106, because the audit job then ends last.
- **Compiling the audit's modules** is 17 to 21 modules that read the whole library, so every Lean change compiles them again. Its bounds are 101 s (80 to 116) and 108 s (81 to 116) where something compiled.
- **`main`'s own run after the merge** repeats the work: 21 machine minutes for a Lean landing, and 18 for a documentation landing, whose own run takes 1. It is on no landing's path.

## 5. When an old verdict could be used again

**The obligation.** A verdict stands for a new tree if everything the check reads is the same. The key must therefore cover:

1. the check's own text, and every script it calls;
2. every module it reads, found from the imports of the *new* tree, since a list kept from the old run doesn't have what a changed import brings in;
3. what no import names: the audit's pins, exceptions and expected outputs;
4. the toolchain and Lake's options;
5. the machine: the runner's image and Lake's environment, which no file of the tree states.

The record must also come from a green run on a trusted commit, as the store's does today (CB2).

**The controls** (`test_i37.py`), on a small tree:

| Edit | Key of the module-chain test | Key of the coverage tests |
| --- | --- | --- |
| An import added two steps below the client | changes | changes |
| Then an edit of the module it brought in | changes | changes |
| The same edit without that import | stays, rightly | changes |
| A changed or new audit pin | stays, rightly | changes |
| Toolchain, a script it calls | changes | changes |
| Runner image | changes | changes |
| Documentation or Agda | stays | stays |

Two weaker keys fail, as they should: one from the old run's file list misses the edit after the changed import, and one of the modules alone misses the changed pin. That second miss would be a wrong green verdict, since `lake exe coverage` refuses a pin with a wrong reason (self-test 120 checks this in every run).

**How often it would help** (`reuse.py`, the 66 landings that ran the Lean jobs):

| Check | Same key as `main` before the landing | Most it would save there |
| --- | --- | --- |
| The module-chain test (152), which builds a small project of its own | 64 of 66 | 0 s at the median, 116 at most |
| Every test that runs `lake exe coverage`, which loads all modules | 0 of 66 | nothing |

So the check that could be reused isn't the one that decides, and the ones that decide can't be reused. I recommend no reuse of verdicts.

**Without any reuse**, two self-tests (152 and 141) could run beside the build job, since they read sources only. I ran both in a tree that was never built, and they passed. That saves 10 s (0 to 29) by the model, for one more job. It is hardly worth it alone.

## 6. The measured opportunity

**Cause.** With `-o`, Lake calls `Module.packLtar` for each module that has no packed file yet, fetched ones too (`trackOutputsIfEnabled` in `Lake/Build/Module.lean`, Lean 4.36.0). The packing runs one process for each module. `prune-lake-cache.py` uses only the input hash of a module's entry, and drops the packed files (B3 of `doc/TASK-I16.md`). Under Lean 4.25.0 the list named the separate files and nothing was packed. The build steps that compiled nothing show the change: 3 to 11 s in the seven landings from 318 to 354, and 54 to 91 s in the four from 361 to 371, after the port landed with PR 356 on 23 December.

**Trial** (`live_set.py`, on a machine with 4 cores and nothing else running):

| Build from an empty directory | with `-o` | without |
| --- | --- | --- |
| Nothing to compile | 94.0 s, 93.0 s | 0.6 s, 0.6 s |
| The 23 targets that read the whole library to compile, as after a landing | 233.8 s, 238.9 s | 122.4 s, 134.9 s |

So where something compiles the option costs more, 104 to 111 s here, since the packing also delays the modules behind it. The 66 s (50 to 93) that the model gives for such landings in CI counts only the time in which nothing compiled, so it is likely too low.

**What a package that adopts it must show:**

1. *The same live set.* Every target that a build touches leaves a trace file with its input hash, in a build directory that began empty. The job's does: the checkout is fresh, and `early_build.py` deletes the outputs before it changes stores. The trial agrees on one commit. It is an experiment and no proof, so the package should compare both lists in CI for some landings before it drops `-o`.
2. *A wrong list is found.* An entry too few makes a check job compile a module, which it refuses with an error. An entry too many only makes the store larger. The pruner's refusals and its postcondition stay.
3. *A change of Lake's format is found.* The trace files carry a version mark of their own, which the reader has to check as the pruner does for its two formats. My reader checks only the shapes it uses.
4. *The other users.* `shadow.yml` builds with `-o` too, so early builds would also end sooner. `audit-full.yml` runs weekly and can stay.

## 7. Recommendation

One small package for the owner of the integration scripts: take the live set from the trace files, and drop `-o` from the build job and the early builds. Expected: about 70 s less for every landing of Lean code, nothing for Agda and documentation, and little for a landing with both, where the Agda study decides (0 s at the median).

After that the audit's modules (about 100 s where anything compiles) and the coverage self-test (96 s, in the group that ends last most often) are the next to look at. Neither can go without a new argument for its verdict.

## 8. Commands

```
python3 scripts/i37/landing_path.py              # sections 3 and 4
python3 scripts/i37/landing_path.py --pr 552                 # one landing's longest chain
python3 scripts/i37/reuse.py                                 # section 5
python3 scripts/i37/test_i37.py
python3 scripts/i37/live_set.py TREE STORE                   # section 6; about 15 minutes
python3 scripts/i37/snapshot.py 3b80f159 699aec04 scripts/i37/landings.json.gz QUEUE.jsonl...
MYPYPATH=scripts:scripts/i37 python3 -m mypy --strict scripts/i37/*.py
```
