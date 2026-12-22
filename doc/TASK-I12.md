# Task brief: step I12 (integration: the early build raced, main's own check followed per change)

22 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I11-V22-A7-P21-G12-M6.md` (section 1), and `doc/DESIGN.md` D29

**Near the root:** nothing. Scripts, workflows and documentation. **It lands first and alone.**

## Goal and scope

Step I11 let a change's run take the early build of the very tree it tests (CB3). Three things about it are not yet right: what it costs isn't recorded, only what it saves; a run may wait ten minutes for an early build that helps nobody; and `main`'s own compilation of a landed change, which is the safeguard Tim asked for, is looked at only through the newest finished run.

Parts, in stop order:

- **I12.1** `main`'s own check, followed for each landed commit.
- **I12.2** The early build raced against the ordinary one.
- **I12.3** Signed costs, and three rates.
- **I12.4** Planned prerequisites recorded when a change is registered; both clocks.
- **I12.5** The stand-in for `AuditEqual` tested.

You may edit `scripts/`, `.github/workflows/`, `doc/CHECKS.md`, `doc/integration/`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read at `6b8d971`, and each confirms the review:

- `scripts/integrate.py`, `backstop_red`, reads the newest completed push run on `main` and nothing else. If an older commit's run fails after a newer one passed, or is red and then followed by a green one, it reports nothing.
- `scripts/store-artifact.py`, `find_early`, polls for up to 600 seconds before the ordinary build starts.
- `scripts/merge-log.py`, `shadow_saving`, takes the maximum with zero, and a build that failed or never ended counts zero. So a loss can't be seen.

Run on GitHub's record of the final runs of 308 to 313 and 315:

- **From the end of the build to `all green`:** 263 to 405 seconds, median 290, as the review says.
- **What a further split would gain.** Building the late modules took 52 to 225 seconds inside the audit job. If that were a job of its own, about 165 seconds would be saved on 313, about 13 on 309, and nothing on the others, where the self-tests end last. The restoring of the store varies from 22 to 128 seconds on the same content. So there is no fourth group and no further split in this step.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| L1 | What is followed | Every commit that landed on `main` and changed code. Its state is computed from GitHub's record each time and stored nowhere: *verified* (a successful push run on that commit), *pending* (none has concluded), *red* (one failed). A cancelled run is not a verification. |
| L2 | When red ends | Only when a later run **of that commit** succeeds, or by a recorded resolution that names the commit, the cause and the change that fixed it. A green run of a newer commit doesn't end it: it may have compiled from `main`'s cache what the older one failed on. |
| L3 | What the queue does | Red stops it. Pending doesn't, and is listed with its age; one older than an hour is reported. |
| L4 | How far back | From the newest commit before which everything is verified or resolved. The report says which commit that is. |
| L5 | The race | The ordinary build starts at once. Beside it, the run looks for the early build, and fetches and unpacks it into a **fresh** directory. If that is complete before the build ends, the build is stopped, the run continues from the early store, and `lake build` runs to its end on it as today. A partly unpacked store is never read, and the two stores are never merged. |
| L6 | Why a race and not a cap | The review asks for waiting to be bounded by its likely benefit. That needs an estimate of a build's remaining time. With a race there is nothing to estimate: the loss is the disturbance of a build that was running anyway, and one download. If stopping a build and changing its store proves unreliable, fall back to a wait of at most the time saved in the median so far, and say so. |
| L7 | The log | For each early build: the time to look it up, to wait, to fetch and to unpack; what each job was; why it wasn't used; the time to the change's verdict; the minutes of machine time; and `main`'s own result for that commit. The saving is signed. A failed or unfinished build is a cost, not a zero. |
| L8 | Three rates | The tree was predicted exactly; a store was there to be used when it was wanted; it was in fact used. Never one number for the three. |
| L9 | When it is judged | After ten eligible pairs, among them at least one red, one late and one unused early build. Made by hand on disposable branches where the queue doesn't supply them, and marked so. |
| L10 | Prerequisites | Known when a change is registered ("after 310"), they are recorded then, with when they end. The time spent waiting on one is apart from the time in the queue. An overtake with no reason is shown as unexplained, as 308's is. |
| L11 | Clocks | Both stay: from first readiness and from the latest. Medians, longest, and the count within 45 minutes for each. |
| L12 | `AuditEqual` | Stays in the audit job. |

## Theorems

None.

## Tests

| Id | Test |
| --- | --- |
| T1 | L1 to L4 on recorded data, in both orders of completion: older red after newer green, older green after newer red; a rerun that succeeds; a cancelled run; a resolution that names another commit is refused. |
| T2 | L5: the early store wins, loses, arrives broken, and arrives as the build ends. In each case the result of the job is that of an ordinary build, and a wrong store fails as CB1's tests say. |
| T3 | L7: a red early build gives a negative saving. |
| T4 | The stand-in for `AuditEqual` and the real module have the same imports, read from the files; no job that builds the stand-in can publish a store; the comparison's self-test uses the real module. Each is broken once and caught. |
| T5 | `main`'s run still reads no early build and no published store (I11's test, kept). |

## Acceptance criteria

1. Every check that ran before runs, with the same verdict.
2. For each commit landed since `21e710e`, its state under L1.
3. No run waits for an early build before starting its own.

## Out of scope

More than one early build at a time. Reusing a verdict. A fourth group of self-tests. The branches that this access can't delete, which Tim must.

## What to report back

`doc/reports/REPORT-I12.md`, and the entry `doc/trace/I12.md`: L2's list; the three rates; the signed total; whether CB3 has earned its keep so far, or how many pairs are still wanted.
