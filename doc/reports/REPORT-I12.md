# Report: step I12 (the early build raced, `main`'s own check followed per change)

22 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-I12.md` · Trace `doc/trace/I12.md` · PR 318

## 1. Summary

- **I12.1:** each commit that landed and changed code has a state by `main`'s own runs. Every one since 19 December is verified. An older red one can no longer hide behind a newer green one.
- **I12.2:** no run waits for an early build before starting its own. The early store is unpacked beside the ordinary build and taken only if it is complete first. Stopping a build and changing its store works, with Lake in a test and on GitHub's machines, so the fallback of L6 isn't needed.
- **I12.3:** on the four early builds of the last round, the race would have saved **13.2 minutes** in all, signed. The rule it replaces, a wait of up to ten minutes, would have saved **5.9**: the red one of 313 cost seven minutes.
- **I12.4:** a planned prerequisite is recorded when a change is registered, and both clocks are in the log.
- **I12.5:** the stand-in for `AuditEqual` is held to its bounds by a test, each bound broken once.

**Has CB3 earned its keep? It isn't known yet, and the first signs are modest.** Two landings have used an early build; they saved 3.3 minutes together, for 24 runner minutes. Ten eligible pairs are wanted (L9); section 4 has the count.

Every check that ran before runs, with the same verdict.

## 2. `main`'s own check (L1 to L4, T1)

`scripts/main_checks.py --since 21e710e`, at 14:30 UTC:

| Landed (UTC) | PR | Commit | State | Run |
| --- | --- | --- | --- | --- |
| 10:09 | 308 | `21e710e949` | verified | 51030497971 |
| 10:29 | 310 | `9e48c4193c` | verified | 51034447966 |
| 10:41 | 309 | `e38dd99555` | verified | 51036828692 |
| 10:57 | 311 | `aefad1476b` | verified | 51039782418 |
| 11:09 | 312 | `0a36e4d24b` | verified | 51042191101 |
| 11:52 | 313 | `67e8952c7c` | verified | 51050412829 |
| 12:00 | 314 | `7c0fa7b9f9` | verified | 51052113372 |
| 13:18 | 315 | `4beda44023` | verified | 51067426688 |

316 and 317 changed documentation only. **L2's list is empty:** nothing red, no resolution recorded.

**How far back (L4).** The script follows from `060622a951` (PR 186, 19 December), where `main`'s first-parent history begins to hold every landing: 104 landings that changed code, all verified, up to 315. Of the 183 runs before it, one was red and two were cancelled:

| Commit | PR | Run | What is known |
| --- | --- | --- | --- |
| `e2be074a7f` | 150, 18 December | 50352050849, red | "Build and audit" failed; the runs of later commits passed. This is the case that L2 is about, from before CB3, when no landing rested on an early build |
| `71b0c6597e` | 128, 18 December | 50215499205, cancelled | by hand, after four minutes |
| `1249d05fd2` | 184, 19 December | 50453658493, cancelled | documentation only |

**Choices.** A rerun that is under way, or was cancelled, leaves a red commit red. A documentation-only landing is listed when it is red and otherwise left out. A resolution is a file, `doc/integration/red/<commit>.txt`; its repair must have landed after the commit. The brief leaves open how a repair can land while red stops the queue: the pull request that brings the resolution, and names itself in it, may; no other may.

## 3. The race (L5, L6, T2)

The fetch starts as a background process at the head of the build job, beside the restoring of the ordinary stores. The `Build` step runs the ordinary build and watches for the early store. When that is complete first, the build's whole process group is killed, everything it wrote is deleted (its store and `.lake/build`), the early store is moved into its place, and `lake build` runs to its end with the same arguments.

| T2's case | Where | Result |
| --- | --- | --- |
| wins, green and red source | self-test; with Lake, killed in a slow module | the source's verdict; with Lake 0 modules compiled by the second build, and the live set of an ordinary build |
| loses, green and red | self-test | the ordinary build's verdict |
| arrives broken: cut short, empty, missing | self-test | the ordinary build's verdict |
| arrives as the build ends, six offsets | self-test | one or the other, whole |
| another tree's store, with a failing `#guard` | with Lake | red |

**On GitHub's machines.** An early build of PR 318's own tree was made by hand, and its run started again (run 51085240746, second attempt): looked up in 3 s, fetched in 5, unpacked in 14 (492 MB), all of it while the job was restoring its ordinary stores. So it was complete before the ordinary build began, nothing was compiled, and the audit, the imports and the self-tests ran on that store with the verdicts of the first attempt.

**Taken in the middle of a build.** On a disposable change (PR 319, closed), the early store arrived 548 s into the ordinary build, which had compiled 141 of 142 modules. The build was killed, the store put in its place, and the second `lake build` ended after a few seconds with nothing compiled; the run was green. Two landings have since done the same: 323 (187 of 199 modules compiled when it was stopped) and 322 (55 of 105).

**A disagreement.** The design (`doc/DESIGN.md` D29) and `doc/integration/PLAN.md` section 9 agree with the brief here. The review asked for a cap and a sample of ordinary builds kept as a control; the brief decided for the race, which needs neither. What stands for the ordinary build in the log is then the early build's own compilation of the same tree from the same stores.

## 4. Costs and rates (L7 to L9, T3)

The last round, replayed (no run could use an early build yet, so what the race would have given is computed from the recorded times):

| Change | Front | Tree as predicted | Early build | Its runner min | `main`'s own run | Saved by the race, min | Saved by waiting, min |
| --- | --- | --- | --- | ---: | --- | ---: | ---: |
| 309 | 310 | yes | green, in time | 5 | verified | +3.6 | +3.6 |
| 311 | 309 | yes | green, in time | 8 | verified | +5.6 | +5.6 |
| 312 | 311 | yes | green, in time | 5 | verified | +4.1 | +4.1 |
| 313 | 312 | yes | **red** | 9 | verified | **−0.1** | **−7.4** |
| | | | **Signed total** | 27 | | **+13.2** | **+5.9** |

The three rates on it: predicted exactly, 4 of 4; there when wanted, 3 of 4; used, 0 of 4, since nothing could use one.

**How a saving is reckoned.** Used: what the ordinary build would have taken, less what the run spent on both its builds. The ordinary build was stopped, so its length is estimated twice, by the early build's own compilation and by the pace the ordinary one had reached, and the lower counts. (With the first alone, 323 would show 4.2 minutes instead of 0.5: its early build ran on a slower machine.) Not used: a loss, of at most the time in which something was looked up, fetched or unpacked beside the build. Seconds lost in a build that a download disturbed can't be seen, so that is an upper bound.

**The count so far (L9), after the round of 22 December** (`doc/integration/merge-log.md` section 3.10):

| Change | Front | Tree as predicted | Early build | Taken after, s | Its runner min | `main`'s own run | Saved, min |
| --- | --- | --- | --- | ---: | ---: | --- | ---: |
| 323 | 324 | yes | green, used | 522 | 14 | verified | +0.5 |
| 322 | 323 | yes | green, used | 191 | 10 | verified | +2.8 |
| 318, by hand | | yes | green, used | 0 | 1 | | +0.3 |
| 319, by hand, disposable | | yes | green, used | 545 | 10 | | 0.0 |
| | | | **Signed total** | | 35 | | **+3.7** |

Four of the ten pairs; predicted, there and used, 4 of 4 each. A red, a late and an unused one are still wanted; if the queue doesn't bring them, they will be made by hand. The replays above aren't counted.

**A limit that the count won't change.** An early build begins when the build of the change in front has ended, and the next change's own build begins when the front has landed. So the head start is the front's remaining checks (4 to 5 minutes in this round) and the time to land it and refresh the next (about 2), and a saving can't be larger.

## 5. Prerequisites and clocks (L10, L11)

The same round with the new table:

| Clock | Median, min | Longest | Within 45 |
| --- | ---: | ---: | ---: |
| From the first readiness to landing | 25.9 | 47 | 5 of 6 |
| From the latest readiness | 12.4 | 47 | 5 of 6 |
| From the latest, the wait for a planned prerequisite left out | 12.4 | 27 | 6 of 6 |

309 waited 19 minutes for 310, which is now a cause of its own. That 308 overtook it is shown as UNEXPLAINED. The record held 309's wait only from the moment the queue saw it, ready and blocked; from now on it is written when the integrator registers the change (`--blocked 309:310`), ready or not.

## 6. The stand-in (L12, T4)

`ci-targets.py --self-test` reads the real module and the stand-in made from it in two ways, and finds the same imports; it reads the workflow and finds the stand-in in the `self-test` job alone, which publishes and caches nothing; and it finds no check self-test that names a late module or runs its comparison. The comparison's own tests, on equal and on altered walks, are in `Cleap/Tests/`, which the build job compiles for real. Each of these was broken once in the test, seven ways, and caught.

## 7. Proposals

None for the design. Tim may delete the `shadow/...` branches and `claude/i12-pair-trial`; this access can't.
