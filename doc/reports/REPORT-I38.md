# Report: step I38 (does a build without `-o` leave the same store)

25 December 2026 · Claude for Timothy Barbour · Brief: "I38" in `doc/TASK-LEAN-AFTER-562.md` · Scripts `scripts/i38/` · Trace `doc/trace/I38.md` · Base: main `d99d033`, Lean 4.36.0

## 1. Answer

**Yes, in every case I tried.** Real builds without `-o`, pruned by the input hashes in Lake's own trace files, left the same store as today's way: the same records, the same files, and the same SHA-256 of every file. A clean consumer with no network then compiled nothing from it.

| Whole library, 4 cores | Runs of each way | Build, with `-o` | Build, without | Stores |
| --- | --- | --- | --- | --- |
| From an empty store, all 1,168 targets compiled | 1 | 1,218 s | 1,095 s | the same |
| Everything in the store | 3 | 63.4 s (62.6 to 66.7) | 0.6 s (0.5 to 0.6) | the same each time |
| The 23 targets that read the whole library compiled, as after a landing | 3 | 159.2 s (158.5 to 169.9) | 100.6 s (97.5 to 105.0) | the same each time |

- **Net saving here:** 62.6 s where nothing compiles and 60.7 s where the 23 targets do, at the median of the paired differences and after 0.2 s for reading the trace files. I37 estimated 72 s (50 to 97) of a landing's checks in CI. That is still an estimate, since nothing here ran in CI.
- **Recommendation:** adopt it in the two stages of section 6. Both edit CI, so they need Tim's decision. Nothing is changed by this step.

**What kind of evidence this is.** These are finite tests on one commit of the library and a small package, not a proof. That the trace files name every live target rests on reading Lake's source for 4.36.0, on these tests, and on the consumer's check in every run (section 5).

## 2. What each way does

| | Today | Candidate |
| --- | --- | --- |
| Before the build | | `lake_live.py begin`: refuses if the build directory is already there, and leaves a token |
| Build | `lake build --wfail -o LIST` | `lake build --wfail` |
| Live set | the list, for which Lake packs every module into an archive | `lake_live.py collect`: `depHash`, `outputs` and kind of each trace file |
| Pruning | `prune-lake-cache.py` | the same `plan`, refusals and postcondition, imported from that file |

The candidate asks more of each record than today's way. Today a module's entry names only its archive, so the pruner can check no more than the record's form. The trace states the module's outputs, and the record must state exactly the same.

**Which build directory survives, and which traces may be read:**

| Path of an early store (`early_build.py race`) | Directory that survives | Traces |
| --- | --- | --- |
| None, too late, or broken | the ordinary build's, from a fresh checkout | the one build's |
| There before the build | the only build's, on the early store alone | the one build's |
| Arrives during the build | the second build's: the first is killed, then its directory and the store are deleted | the second build's only |
| `shadow.yml` | the one build's, from a fresh checkout | the one build's |
| Failed or killed build | what it wrote so far | **none**: `collect` refuses any exit code but 0 |

So a trace may be read if the directory didn't exist before the job's build step, the step ended with 0, and the file is no older than the token. `collect` checks all three.

## 3. The small package

`scripts/i38/test_i38.py` runs 12 tests in about a minute, 11 of them with Lake itself, and `scripts/test_lake_live.py` tests the reader's refusals alone. The package has ordinary modules, one of the module system (three `.olean` files) and an executable. Each way has its own directory and store, copied and never linked. Every green case requires the same verdict, the same compiled targets, the same store by content, and a consumer in a fresh directory without network whose `lake build --no-build --wfail` succeeds.

| Case | Result |
| --- | --- |
| Empty store; all in the store; one module changed | the same; the second leaves the store as it was |
| A module renamed; the executable deleted | the same; the old records and files are gone |
| Other options for the C compiler; other options for Lean | the same; the first rebuilds object files only |
| A stale record that names live files, and a stray file | the same; both dropped |
| A module outside the default targets, reached by an import alone | the same (see below) |
| Early store before, during and after the ordinary build, through `early_build.py` | the same |
| A warning, a failing `#guard` | both ways red; no live set, no pruning |
| A build killed halfway | it has traces; `collect` refuses it, and `begin` refuses its directory |

**A gap I looked for and didn't find.** Lake adds a module to the `-o` list only when something asks for its code generation. A module reached only by an import could then be missing from today's list. In 4.36.0 every import asks for it (`Module.fetchExportInfo` goes through `computeMetaExportInfo`), and the test agrees. So neither way is short there.

**What is refused**, each with a test, and always before anything is deleted:

- another version mark, a key too many or too few, a key stated twice, a trace cut short;
- an input hash that isn't 16 lowercase hexadecimal digits;
- a trace in an unknown place, of a separate code generation (`.ir.trace`), or of a forbidden build (`.nobuild`);
- outputs of a file where a module is expected, and the reverse;
- one input with different outputs in two traces;
- an output without its trace, or a trace without its output;
- a trace older than the token; no token, or another directory's;
- a live list that is cut, repeated, or of another format;
- in the store: a record that is missing, damaged or different; a missing file; a second scope.

## 4. The whole library

Two worktrees of the base commit, one for each way. `cold.py` compiled each from its own empty store, in different directories and hours of the same machine.

- **The compiled outputs are reproducible.** Both runs compiled the same 1,168 targets, and all 3,160 files and 1,168 records agree by content. So there is no nondeterminism to explain in the stores. The compressed archives differ by about 1,600 of 587 million bytes, though the files in them are the same. I didn't look for the cause; file times are the likely one.
- Today's build also wrote 956 archives, which the pruner dropped. The candidate had nothing to drop.

Then `whole.py`, three rounds for each scenario, the two ways taking turns at going first. Each run started from a fresh copy of that way's own pruned store. Seconds, median (range):

| | All in the store: today | candidate | 23 targets to compile: today | candidate |
| --- | --- | --- | --- | --- |
| Copying the store (setup) | 1.1 (1.0 to 1.1) | 1.0 (0.8 to 3.0) | 2.6 (1.0 to 3.1) | 1.0 (0.9 to 3.0) |
| **Build** | **63.4 (62.6 to 66.7)** | **0.6 (0.5 to 0.6)** | **159.2 (158.5 to 169.9)** | **100.6 (97.5 to 105.0)** |
| Reading the traces | | 0.2 | | 0.2 (0.2 to 0.4) |
| Pruning | 0.1 | 0.1 | 0.2 | 0.1 |
| Packing (`tar --zstd`) | 9.9 (8.8 to 9.9) | 9.4 (8.7 to 9.5) | 9.8 (9.1 to 9.9) | 9.7 (9.6 to 9.7) |
| Size to transfer | 587 MB | 587 MB | 587 MB | 587 MB |
| Clean consumer | 5.1 | 5.0 | 5.1 | 5.2 |
| Build: today less candidate, by pairs | 62.8 (62.1 to 66.1) | | 61.0 (58.6 to 64.9) | |

- All 12 consumers compiled nothing. About 4 s of a consumer's time is my hashing of the store before and after it.
- The cold builds ran once each, and both shared the machine with my other work. Read their times as rough.
- **Downstream checks:** in a fresh directory without network, on each of the two stores, `lake build --wfail` compiled nothing, and `lake test`, `lake exe coverage` and `lake exe inventory` passed.
- **Controls:** with one `.olean`, one object file or one record deleted from the candidate's store, the consumer's check failed each time.

## 5. What prevents a bad publication

**Completeness can't be established from the build directory alone.** The reader notices a missing trace when the output it belongs to is still there (planted, and refused, while the record still existed). If the trace and all its outputs were gone, it would not notice. The pruned store would then lack a record. What catches that is a separate check:

1. **The check jobs**, as today: `restore-build` replays the store and fails if anything was compiled. My consumer makes the same demand, and the planted case failed it.
2. **The cache is saved before those jobs run**, also as today. A short store in the cache makes a later build compile more. It can't make a wrong verdict, since pruning only deletes.
3. **I propose one more, in the build job:** `lake build --no-build --wfail` in a fresh directory from the pruned store, before it is packed. It takes about 1 s here, and a short store would then be neither cached nor published.

**One thing no check of Lake's sees, in either way:** Lake trusts a file's name. With an `.olean` replaced by other bytes under the same name, `--no-build` still succeeds, and only loading the module fails. The audit and coverage jobs load every module. This isn't new, and the change doesn't affect it.

## 6. Proposed rollout

**Tim approved both stages on 25 December 2026.** Both are done, and CI builds without `-o` since: check CB4 of `doc/CHECKS.md`. The result of the canary is at the end of stage 2.

Neither stage should start inside the measuring window of the batching pilot (PR 587), since both change the length of a landing.

**Stage 1, comparison only.** Today's path stays and decides everything. In `ci.yml` and `shadow.yml`:

1. `lake_live.py begin` before the build step;
2. after the unchanged build and today's pruner, `lake_live.py collect`, then `lake_live.py prune --dry-run` on the pruned store. It must refuse nothing, want to drop nothing, and keep the numbers of records and files that the pruner printed. A record that today's list lacks shows as a refusal, and one that the traces lack shows as a drop;
3. one line in the job's summary: the two counts, and "same" or "different".

I ran these steps once on the whole library: both kept 1,168 records and 3,160 files, and the comparison took 0.4 s. This stage saves nothing yet. A difference doesn't fail the job, but it ends the rollout until it is explained. Ten landings of Lean code, at least three of them on an early build, all the same, lead to stage 2.

**Stage 2, canary without recording.** One input of each workflow chooses the way for the whole job, and the summary names it. With `traces`, the job runs `begin`, `lake build --wfail`, `collect`, `prune`, the replay of section 5, item 3, and only then packs and saves.

- A refusal or a failed replay fails the job. It never goes over to `-o` by itself.
- The old way is a new run with the input set back, from a fresh checkout and freshly restored stores.
- Five ordinary jobs and five early builds, with no difference, successful consumers, and at least 40 s less in the build step at the median, lead to the switch. Any mismatch stops it.

**Result of the canary** (26 December). All ten pairs hold the same store by content, and every run is green. The build step's seconds:

| Pair | Commit | Compiled | With `-o` | Without | Saved |
| --- | --- | --- | --- | --- | --- |
| ordinary 1 | landing #805 | 0 | 121 | 1 | 120 |
| ordinary 2 | landing #908 | 49 | 309 | 150 | 159 |
| ordinary 3 | #913 merged into `884cd9af` | 154 | 551 | 429 | 122 |
| ordinary 4 | #898 merged into `884cd9af` | 20 | 200 | 133 | 67 |
| ordinary 5 | #917 merged into `884cd9af` | 18 | 175 | 105 | 70 |
| early 1 | `dbb1bf36`, from #850 and #857 | 213 | 802 | 572 | 230 |
| early 2 | the same | 213 | 687 | 687 | 0 |
| early 3 | the same | 213 | 761 | 571 | 190 |
| early 4 | the same | 213 | 690 | 610 | 80 |
| early 5 | the same | 213 | 614 | 680 | -66 |

The median saving is 120 s for ordinary builds and 80 s for early ones. The canary asked for 40. Collecting, pruning and the replay cost about 2 s more than the pruner of `-o`, up to 6 s.

How far this goes:

- The twins ran on different machines. In the early builds, which compile for ten minutes, that difference is as large as the saving, so their median is a rough figure.
- The five early pairs are one commit, so they repeat one comparison of content.
- Ordinary pairs 3 to 5 are test merges of waiting changes, since too few Lean landings had a base whose store is saved. The twins of pair 1 started from different stores, and neither compiled anything.
- One more run, on an older head of #884, was red with `-o`: it declared names that its base has too. #917 took its place.

`audit-full.yml` runs weekly and keeps `-o`. A new Lean version changes the version marks or the keys, and the reader then refuses until someone has looked at it, as the pruner does now.

**Going back**, for a future reviewer. I have not run these:

```
git revert -m 1 <merge commit of the stage>          # through a pull request and the queue, as any change
# only if a store of the canary is suspect: its cache entries, by id
gh api 'repos/trbarbour/cleap/actions/caches?key=lakestore-v4-&per_page=100' --jq '.actions_caches[] | [.id, .key, .created_at] | @tsv'
gh api -X DELETE repos/trbarbour/cleap/actions/caches/<id>
# and its published artifacts (they expire after 2 days, an early build's after 1)
gh api repos/trbarbour/cleap/actions/runs/<run>/artifacts --jq '.artifacts[] | [.id, .name] | @tsv'
gh api -X DELETE repos/trbarbour/cleap/actions/artifacts/<id>
```

Changing the namespace from `lakestore-v4` to `v5` discards every store at once, at the price of one cold build.

## 7. Left open

- **CI's machines and GitHub's cache and artifact steps.** Only stage 1 can show those.
- **Other commits.** The library was compared on one. The small package covers the changes between commits.
- **Separate code generation** (`.ir.trace`). No target here uses it. The reader refuses it.
- **The reader** was `scripts/i38/live_set.py` when this report was written. With stage 1 it moved to `scripts/lake_live.py`, and its tests to `scripts/test_lake_live.py`.

## 8. Commands

The environment was Lean 4.36.0 on Linux x86-64, 4 cores and 15 GB, with `LAKE_ARTIFACT_CACHE=true`, `LEAN_ABORT_ON_PANIC=1`, and `LAKE_CACHE_DIR` set to the way's own store.

```
python3 scripts/i38/test_i38.py                              # section 3; about 1 minute
python3 scripts/test_lake_live.py                            # section 3, the refusals
git worktree add --detach WORK/a/tree d99d0331               # and WORK/b/tree
python3 scripts/i38/cold.py build WORK a                     # and b; about 20 minutes each
python3 scripts/i38/cold.py compare WORK
python3 scripts/i38/whole.py WORK --rounds 3                 # about 20 minutes
MYPYPATH=scripts:scripts/i37 python3 -m mypy --strict scripts/i38/*.py
```

The two cold builds were started by a small shell script with the same commands as `cold.py build`, which I wrote while they ran. Both ended with exit code 0. `cold.py compare` and everything after it ran as shown.
