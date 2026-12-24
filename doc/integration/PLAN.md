# Integration: requirements, where the time goes, and a plan

21 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-E12-G9-P18-A4-R4-M3-I6-V19.md` (section 1), `doc/integration/merge-log.md` and `doc/reports/REPORT-I6.md`

This is a plan, with its evidence. Where it needs a rule changed, it says so; Tim's decisions of 21 December are in section 6. The briefs it leads to are `doc/TASK-I7.md`, `doc/TASK-I9.md` and `doc/TASK-I8.md`.

## 1. The problem

Median minutes from opening a pull request to its merge: 25 over the 37 of the baseline; 136, 65 and 69 in the three rounds since the single-integrator rule. Median from approval to landing: 22 in round 2, 44.5 in round 3. In the same period about eight threads were producing changes, five of them within 35 minutes in round 2.

## 2. Requirements

| # | Requirement | Why |
| --- | --- | --- |
| N1 | The tip of `main` is always a tree that passed every gate, as that tree. | The fault of 20 December: a clean textual merge that didn't compile. |
| N2 | Reviewed changes land at least as fast as they arrive, in a busy hour. | Otherwise the queue grows without bound, whatever a single landing costs. |
| N3 | From approval to landing: a median of 15 minutes and nine in ten within 45. | Targets, so that a change can be judged. Tim may set others. |
| N4 | No gate runs twice on one tree. | Runner time, and waiting for a verdict already known. |
| N5 | A reused result preserves the verdict (warnings and compile-time tests included). | D29; the store's incident of 20 December. |
| N6 | Nobody is needed to move the queue between gates. | A person or an agent noticing that a run finished is a wait of unbounded length. |
| N7 | Review and attribution of each change survive. | L13; the trace. |

## 3. Where the time goes

Measured on 21 December, from GitHub's API and the repository.

1. **Every landing waits for a run that verifies nothing new.** Since round 3 a refresh starts only after `main`'s push run for the new base has finished, so that the refresh finds `main`'s store. The last thirty push runs on `main` took 14.4 minutes on average (5.3 to 25.9). But the tree that lands is the tree the landing run tested: for four landings of 20 December (`b5da21f`, `0d00090`, `024686e`, `9854fac`) the merge commit's tree equals `git merge-tree` of its two parents. The push run rebuilds that tree because a pull request's cache can't be read from `main` (GitHub scopes a cache to the ref that wrote it, readable from the default branch downwards only). So about a quarter of an hour per landing goes to re-deriving a store that already exists in another scope.
2. **A fixed floor of ten minutes, three quarters of it one step.** The landing run of pull request 271 built no module and took 594 seconds: 447 in "Self-test the checks" (`scripts/test-checks.sh`), 72 in coverage, 30 in the owner-import check, 27 in the build. For 272 (19 modules built): 274 of 477 seconds in the self-test. For 254 (372 built): 572 seconds of build, 287 of self-test. The self-test runs last, alone, in the one job, in every run, `main`'s included.
3. **Waiting between gates.** Of the 303 minutes from the landing of 267 to that of 254, the seven final builds were about 79 (Astra's table; I checked two of its rows against the API). About 104 minutes followed a finished build and about 120 preceded one. For 271 and 273, which built nothing, 35 and 47 minutes passed between the end of the build and the merge.
4. **A serial queue.** With one landing per service time, and a service time of a `main` run plus a refresh run plus the waits, the queue serves between one and two changes an hour. Five arrive in 35 minutes. The store doesn't change this, and neither does a faster build: the limit is one tested candidate at a time.
5. **Most changes rebuild most of the tree.** On the import graph of `main` (560 modules), 18 of the 33 code landings since 20 December have a rebuild set of at least 250 modules; the median is 360.
   - `Cleap.Meta.Inventory` is a list of the library's modules, one entry per line. `Cleap.Meta.Audit` imports it, and 372 modules are downstream. It was edited in 29 commits since 18 December; 62 of the 64 changed lines are list entries. Adding a library module rebuilds two thirds of the tree.
   - `Cleap.Meta.Audit` has 367 modules downstream and was edited nine times. The generators use its axiom walk, to print profiles in `#logic_claims` and its relatives. Its structural checks and their memos, which pull requests 265, 268 and 270 changed, are called only by audit commands.
   - With the list out of the generators' imports, 17 of the 18 are still large: a change that adds a library module usually edits a generator too. With the audit's checks at a leaf as well: 13, and the median falls to 77. (An upper estimate: it assumes each edit of `Cleap.Meta.Audit` was to the part the generators don't call.)
   - The remaining 13 edit a generator (`Keys`, `Connect`, `Lift`, `Capability`, `CaseTree`), which every `@[logic]` client imports. No import boundary removes that; ordering does (section 5, P5).

Not established: how much of items 3 and 4 is review and decision, and how much is idle. Item 3's figures are elapsed time. That is what stage timing (P0) is for.

## 4. Options weighed

**To stop waiting for `main`'s run (item 1).**

- *A. Don't wait; restore `main`'s newest store.* Round 2 did this: 364 of 1,121 rebuilt modules were due to the stale base, 346 of them in one run. Cheap, and bad exactly when a near-root change has just landed.
- *B. Publish the store from the landing run, addressed by tree.* The landing run uploads its pruned store as a workflow artifact named by the tested tree's hash. Artifacts can be downloaded by another run of the repository, whatever its ref. The next refresh, and `main`'s push run, restore it and build nothing. No secret is needed. It must restore only an artifact whose producing run tested a head that has landed.
- *C. A remote store (S3 or R2, `lake cache put` and `get`).* Also serves sibling pull requests. Needs a bucket and a secret from Tim, and write isolation.
- *D. Make `main`'s run short and keep waiting for it.* Follows from B (it would fetch everything) or from splitting the job (item 2), but a wait remains.

Chosen: **B**, with `main`'s push run kept as a backstop off the critical path. C is revisited only if stage timing shows sibling reuse matters.

**To cut the floor (item 2).** Run the checks that don't depend on each other as parallel jobs after the build, each restoring the run's store. Skipping the self-test when "nothing relevant changed" was considered and rejected for now: several of its sections load the built environment, so its input is the whole tree.

**To remove waits between gates (item 3).** A script that the integrator runs in a loop: select, refresh, wait for the recorded pair's checks, recheck both commits, merge, next. A workflow that merges with the repository's own token was rejected: events caused by that token start no workflow run, so a refresh it pushed would never be tested. A bot with its own token is possible later and needs a credential from Tim.

**To serve more than one change per service time (item 4).**

- *E. A candidate of two independent reviewed changes, by script* (Astra's trial): test `main` + A + B once; land both together; split on failure.
- *F. GitHub's merge queue.* It builds exactly these candidates, tests them on the `merge_group` event, lands them in order and splits on failure. It is available to a public repository owned by an organization, and to private ones only on Enterprise Cloud. The API reports this repository as public and owned by a user account, so F needs the repository moved to an organization (free for public repositories). The workflow would need the `merge_group` trigger, and the store keys a case for it.
- *G. Stay serial.* Meets N2 only if the service time falls below the gap between arrivals. After P1 to P3 it may be about ten minutes; in a burst of five in 35 minutes that still leaves the fifth waiting forty.

Recommended: **E as a bounded trial now, F as the lasting answer if the trial pays**, since F is E maintained by someone else. Both change the merge rule in `CLAUDE.md` ("one integrator, one branch at a time"). That was Tim's decision, and he took it on 21 December (section 6).

**To shrink what a change rebuilds (item 5).** Library membership as a fact each module states about itself (an environment extension written by a one-line command in the module), read by the generators from the environment; the list stays, at a leaf, as the check that the facts and the categories agree. This is the principle already adopted for pins: local facts are stored locally, and global ones are recomputed in a check. Reading the list from a data file at elaboration was rejected: Lake wouldn't see the dependency, and a cache hit would no longer preserve the verdict (N5). And the part of the audit that generators call (the axiom walk and profiles) is parted from its structural checks and memos, which only audit commands run.

## 5. The plan

| # | Change | Removes | Needs | Brief |
| --- | --- | --- | --- | --- |
| P0 | Stage timing computed from the API by a script: for each change, the times of approval, queue entry, refresh, runner start, build end, last check, merge; each wait with a named cause. The hand tables stop. | Guessing | Nothing | I7 |
| P1 | Checks as parallel jobs after the build. | Most of the ten-minute floor | Nothing | I7 |
| P2 | The store published from the landing run, by tree; a refresh no longer waits for `main`'s run. | About 14 minutes per landing | A change to the decision of 21 December ("a refresh waits for `main`'s push run"), which was made because the store wasn't reachable any other way | I7 |
| P3 | A script moves the queue. | Waits between gates | The Codex rule of `doc/CHECKS.md` rule 5 (a conflict-free refresh keeps the earlier review), confirmed on 21 December | I7 |
| P4 | Library membership local; audit records apart from audit checks. | The largest avoidable rebuilds | Nothing | I9 |
| P5 | Planning: each brief names what it may edit near the root; a round has at most one near-root change beside the generators' own work, and it lands first. | Rebuild cascades between siblings | Nothing (done in this round's briefs) | all |
| P6 | Two independent changes as one candidate; then the merge queue. | The serial limit | The trial: adopted on 21 December. The queue: the repository owned by an organization, decided after the trial | I8 |

Order: P0 to P3 are one step and change no Lean source, so they can land while everything else is in flight. P4 is the round's one near-root change. P6 waits for P0's figures as its baseline.

What to expect, stated so that it can be refuted: after P1 to P3, a landing that builds nothing takes under five minutes of run time and starts within a minute of the previous landing; the median from approval to landing for changes that aren't near the root is under 15 minutes. If P0 shows otherwise, the cause it names is the next thing to work on.

## 6. Decided by Tim, 21 December

1. **Batching (P6): adopted as a bounded trial.** Two independent changes in one tested candidate, under the exclusions and the stop rule of `doc/TASK-I8.md`. If it pays, GitHub's merge queue replaces the script; that needs the repository owned by an organization, and is decided after the trial's figures. `CLAUDE.md` still describes one change at a time: step I8 proposes its amended text, and Tim edits it before the first candidate lands.
2. **Codex after a refresh: confirmed.** A conflict-free merge of `main` keeps the earlier Codex review; a resolved conflict or an edit asks for a new one. `doc/CHECKS.md` rule 5 says so.
3. **Visibility: public** (the repository was private when the merge log was written). Consequences for the store. A run for a pull request from a fork takes its workflow from the fork's change, can upload artifacts, and writes caches in that pull request's own scope; it can't write `main`'s cache. So: an artifact is a source only when its run belongs to this repository and its head has landed (`doc/TASK-I7.md` K6), and a fork's pull request restores `main`'s store and its own, as any other does. Lake's input hash isn't a defence against a deliberate collision; the restriction on who can write a store is. Worth checking in the repository's settings: that workflows from first-time outside contributors need approval before they run.
4. **Targets (N3): accepted.** A median of 15 minutes from approval to landing, nine in ten within 45.

## 7. After steps I7, I8 and I9 (21 December, second round)

Figures: `doc/integration/merge-log.md` section 3.7, and `doc/reports/REPORT-I7.md`, `REPORT-I8.md`, `REPORT-I9.md`.

| Expected (section 5) | Found |
| --- | --- |
| Median from approval to landing under 15 minutes | 9.5 over twelve landings. Met. |
| Nine in ten within 45 minutes | Ten of twelve. Not met; both cases have a named cause (the memo comparison; a conflict behind it). |
| A landing that builds nothing takes under five minutes of run time | About six: the build at about one, then the longer half of the self-test, four and a half to six. Not met. |
| It starts within a minute of the previous landing | Where nothing else intervened: 281 started one minute after 282. |
| P4: large rebuilds 18 to 13, median 360 to 77 | **Wrong.** 25 to 23, and 317 to 294, over 43 landings. A change that adds a module nearly always edits another near the root. What P4 did give: adding a library module rebuilds 34 modules, where it rebuilt 365. |
| P6: two changes in one candidate | No neighbouring pair of 63 was eligible. |

The error in P4's estimate was to count edits of one file at a time. A boundary is now judged by replaying whole landings.

**Next, in order** (`doc/TASK-I10.md`): the two classification gaps; one file for each contribution in the self-tests and the examples, since those shared files cause the conflicts and most refusals of a pair; the memo comparison under 20 minutes. Then the stage before approval, which is now the longest: its parts are measured first.

**Decided by Tim, 21 December:**

1. **The trial of two changes is parked.** The queue is short (three at most) and a landing takes about seven minutes, so a pair would save about that, and none has been eligible. No candidate lands, the dry run and its script stay, `CLAUDE.md` needs no amendment, and the log records whether a pair would have been admitted, so that the question can be reopened on evidence. The move to an organization falls away with it. This supersedes point 1 of section 6.
2. **A refresh that only regenerates generated files keeps the earlier review,** when the integrator's merge differs from a conflict-free one only in the files that `lake exe inventory --write` writes, and running that command again changes nothing. `doc/CHECKS.md` rule 5 says so; `scripts/integrate.py` learns it in step I10.

## 8. After step I10 (22 December)

Figures: `doc/integration/merge-log.md` section 3.8, with its corrected table; `doc/reports/REPORT-I10.md`; `doc/REVIEW-I10-V21-A6-G11-M5-P20-E14.md` section 1, whose replay and self-test figures were recomputed and agree.

**What I10 changed.** No refresh had a conflict (four of twelve before). The memo comparison takes 14 minutes (53 before). From the last gate to the merge, 0.7 minutes.

**What the round showed.** Both targets were missed: a median of 23 minutes, eight of ten within 45, the longest 105. Seven changes became ready between 04:43 and 05:44, and each held the front for 9 to 23 minutes. Section 4 rejected staying serial (option G) for this reason and the trial of two changes was meant as the answer; no pair was ever eligible. So the question is how to serve a burst with one change landing at a time.

| Option | Longest wait | Within 45 min | Cost |
| --- | ---: | ---: | --- |
| As it was | 105 | 8 of 10 | |
| H. Oldest ready first | 60 | 7 of 10 | None |
| I. Self-tests two minutes shorter | 93 | 9 of 10 | One more machine |
| J. The next change built while the front one is checked | 90 | 9 of 10 | A build for each landing in a burst |
| H and J | 42 | 10 of 10 | |
| H, I and J | 40 | 10 of 10 | |

(The burst replayed with each change's observed service time. The model's assumptions are in `doc/TASK-I11.md`.)

- **H alone counts worse** by the 45 minutes, because it spreads the wait. It is adopted all the same: the old order hid one wait of 105 minutes behind a better count. The longest wait is reported from now on beside N3's two figures.
- **J is overlap, not batching.** A change lands alone. A front change that fails wastes one build and delays nothing. Every check runs on the actual base; the only thing reused is compiled modules, which Lake finds by the hash of their inputs (CB1). It is not the review's proposal to reuse a verdict on an equal tree, which would need more.
- What J needs that isn't allowed today: CB2 admits a store only from a run whose head has landed. The proposal is one more case: a run of this repository whose tree is the very tree under test.

**Next** (`doc/TASK-I11.md`): readiness recorded once; H; the sampled memo comparison out of the build's tail (30 to 55 seconds with nothing beside it); three groups; J measured in shadow, with nothing reading its store.

**For Tim to decide, when the shadow's figures are in:** may a refresh restore the store of J's run? Nothing depends on the answer before then.

**Decided (Tim, 22 December): yes, with two safeguards.** The early build's tree is read from GitHub's record of its commit, and must be the very tree under test. After a landing, `main`'s run compiles the changed modules again, apart from the early build. The rule is CB3 of `doc/CHECKS.md`; the figures are in `doc/reports/REPORT-I11.md` section 5.

## 9. After step I11 (22 December)

Figures: `doc/integration/merge-log.md` section 3.9; `doc/reports/REPORT-I11.md`; `doc/REVIEW-I11-V22-A7-P21-G12-M6.md` section 1. The time from the end of the build to `all green` was computed again from GitHub’s record and agrees (median 290 seconds).

**What the round showed.** From the latest readiness, a median of 12 minutes and a longest of 47, which was planned: 309 waited for 310. From first readiness, a median of 26. Six changes are few, and none was a burst.

**What is not known yet** is whether the early build (CB3) pays. The log takes a loss as zero, so it can’t say.

| Question | Options | Choice |
| --- | --- | --- |
| How long to wait for an early build | A fixed ten minutes (now); a cap by the likely benefit (the review); a race | **A race.** The ordinary build starts at once. The early store is unpacked beside it and taken only if complete first. A cap needs an estimate of the build’s remaining time, and a race needs none. Its cost is a build disturbed by a download |
| What a red run on `main` means | The newest finished run decides (now); each landed commit has its own state | **Each commit.** `main`’s run is the safeguard that Tim asked for with CB3, and a newer green run may have read from `main`’s cache what the older one failed on. The state is computed from GitHub’s record and stored nowhere |
| The audit job, which ended last on 309, 312 and 313 | A job of its own for `AuditEqual`; a fourth group of self-tests; neither | **Neither.** A job of its own would have saved 165 seconds on 313, 13 on 309 and nothing on five others. Restoring the store varies more than that, from 22 to 128 seconds |

**Judged again** after ten eligible pairs, with a red, a late and an unused one among them. If the signed total is a loss, CB3 goes back to a measurement.

**The order of the next round.** I12 lands first and alone. P22 is next, the one change near the root. V23, G13, M7 and A8 land as they are ready. M7’s maximum waits for G13’s last part, and that is recorded when it is registered.

## 10. After step I12 (22 December, evening)

Figures: `doc/integration/merge-log.md` section 3.10; `doc/reports/REPORT-I12.md`; `doc/REVIEW-I12-V23-P22-G13-M7-A8.md` section 4. The build of 324 gives the seconds below (481 modules, 3572 seconds in all, four at a time).

**Where the time goes.** From readiness to landing the median is 14 minutes, within the aim, and seven landings of eight took under 45. What is long is before that, and what is rebuilt: the median landing of 22 December reaches 149 modules, and the longest chain behind the lifter is about 650 seconds.

| Question | Options | Choice |
| --- | --- | --- |
| How to shorten what a change near the root rebuilds | Lean's modules; splitting generators; removing imports that aren't used; splitting slow files | **Imports first, then the slow file.** Tried on a copy: 377 modules in place of 459 for the lifter, the chain about 415 seconds in place of about 650. For `Extract.lean` it gives nothing, and there the split of `AbsCases.lean` does. Modules help once a chain is converted to its end; the generous estimate for the finished migration is a quarter of the compile seconds. Splits of generators are chosen when these figures are known |
| Whether modules are worth it then | Leave them; adopt them for time; adopt them for what a client sees | **For what a client sees** (L25). They do stop a private change on Lean 4.25.0, against what REPORT-I6 F2 and section 3.4 of the log say. The first conversion is one closed group of `KicsLean`, last in the round |
| The last look before a merge | As it is; a shorter pause; thrown away when a read paused | **Thrown away.** The queue should outlast an outage, so the pauses stay, and a look that contains one proves nothing about now |
| Letting 324 pass 323 | Forbid overtakes; allow them; allow them with their cost | **With their cost,** recorded when chosen. One case settles nothing |
| Early builds | Extend; stop; go on counting | **Go on counting** to ten pairs. A shorter chain shrinks what they can save, and is the better gain |

**The order of this round.** I14's first part and I13 first, in either order. Then V24's first part, A9 and P23, one after another: each rebuilds much, so nothing else is refreshed between them. M8, G14 and the later parts of V24 and I14 as they are ready; if M8 needs `AbsCases.lean`, I14's split goes first. I15's third part is last and alone. Prerequisites are recorded when a change is registered: V24, A9 and P23 after I14's first part; I15's third part after all.

## 11. After steps I13, I14 and I15 (23 December)

Figures: `doc/integration/merge-log.md` sections 3.11 and 3.12; `doc/REVIEW-I13-I14-I15-V24-P23-A9-G14-M8.md` section 2. Every change of the round landed within 45 minutes of being ready, with a median of 19.

| Question | Options | Choice |
| --- | --- | --- |
| How to move to the current Lean | In one jump to 4.37.1; every version in turn; stages where a requirement or a gain changes | **Stages:** 4.36.0, then 4.37.1. One jump would mix some hundreds of forced edits with a question about L13. Every version in turn gives eleven cold builds and no more knowledge |
| What may land during the upgrade | Everything; nothing; what the port doesn’t compare | **Documentation only, from the baseline to the port.** Before the baseline, the preparations that compile on both versions, so that the port is smaller and its comparison plainer |
| The build store’s new format | In the port; before it | **Before,** on 4.25.0 (step I16). Else CI is red after a build that is green |
| Which files become modules next | The four files at the bottom of the runtime; the closers, by what they use | **The closers** (step I18). The import lines hide that they need two modules and four small declarations. True import lines come first, and shorten rebuilds by themselves |
| A subject lost from the audit | Trust the lists; compare them | **Compare,** with an error that names the import (step I19) |
| The sampled comparison of the memos | Behind the audit; beside it | **Beside,** if its ordered roots are the same |
| The queue and early builds | Change; keep | **Keep.** An overtake needs a saving for the whole queue. Early builds saved an estimated 23 minutes for 86 of runners in nine uses. Record the time saved at the last check, the work not used and the delays |

**The order of this round.** I16, then I17.1, the baseline, and the port to 4.36.0, with nothing else between the last two. Then V25, P24 and A10 one after another, since each rebuilds much; M9, G15, I18 and I19 as they are ready. A change written on 4.25.0 is built on the new version by its own thread before it asks for its place, and is reviewed again if it had to be edited for it. 4.37.1 comes when Tim has decided, again alone. Prerequisites are recorded when a change is registered: all but I16 and I17.1 after the port.

## 12. After the upgrade, and with a second implementation (23 December, evening)

No new step of integration follows from this round. The order of its landings does.

| Question | Options | Choice |
| --- | --- | --- |
| What lands one after another | All eight; the changes near the root | **A11, V26's first part, G16, I20's first part,** in this order. A11 is small and changes the lifter, under everything; V26 changes the validator; G16 changes one emitter; I20 changes `Core`, under everything, and is easiest to compare when nothing else moves. The thread that is ready early waits, or goes first if the integrator records the overtake |
| M10, C5, I21, the study of recursion, CA3 | In that queue; as they are ready | **As they are ready.** They touch no file of the four, nor of each other, but for the reader's file in I21's first part, which waits for a gap |
| A check across `agda/` and the rest | Allowed; refused; declared | **Declared.** `scripts/change_routes.py` decides which jobs a change needs from its paths. A check that reads across the boundary changes that script in the same pull request. No brief of this round needs one |
| A second kernel over our files | A required job; a weekly one; none | **Weekly, and required by nothing** (step I21). Measured once, on 4.36.0: exporting `Cleap` with all it imports takes 50 seconds and 835 MB, and `con-ron --verified` accepts its 181,714 declarations in 3 minutes on four cores; for `KicsLean`, 24 seconds and 1 minute, 68,296 declarations. A required check would be a new gate, and Tim's decision |
| The comparison of the memos | Beside the audit, as now; in the build job | **A trial of matched runs** (I21), measured at the last required check |
| Where a landing's time goes | One figure; two | **Two.** I18 took 55 minutes from ready to landed, up to 40 of them behind other changes, with nothing wrong in its build. Waiting for the front and compiling are reported apart, and the slowest landings beside the median |

## 13. After the review of everything through step I17D (23 December, night)

Figures: `doc/integration/merge-log.md` section 3.14; `doc/REVIEW-LEAN-THROUGH-399.md` section 5. The queue's wait was nought at the median. What costs time is what a change rebuilds, and files of text that two changes edit.

| Question | Options | Choice |
| --- | --- | --- |
| What lands one after another | All; the changes near the root | **I22's first part, A12, C6's first part, G17's first part, I22's third part,** in this order. I22's first part is small, and shortens the rebuilds of those behind it. The thread that is ready early waits, or goes first if the integrator records the overtake |
| M11, V27, the rest of C6, I22's second part, I17E, the rest of I21 | In that queue; as they are ready | **As they are ready.** V27's third part touches the validator, and waits for a gap |
| A build made early, when the queue starts again | Built again; found by its tree | **Found by its tree.** The build of 392 was made a second time after a restart, and served nothing. Before an early build starts, its tree's identity is looked up among the finished ones and those that are running, and the same tree isn't built again. The case of 392 is the test. The integrator has written it already (PR 402) |
| What an edit costs | One figure for a change; three | **Three, measured apart:** a private proof, a public interface, a private body of `Search`. For each the modules reached, and the time to the last required check (I22) |
| Text that everyone edits | As now; one file for each step | **One file for each step,** as the rules have it. I20 met a conflict in `doc/CHECKS.md`: a new rule there goes in the last commit before review |
| The stand-in for the comparison of the memos | Delete it now; after the trial | **After the trial** of I21: three matched pairs of runs, at most one minute later at the last required check, and the same planted faults caught in both layouts |
| The weekly second kernel | Its verdict; its verdict and counts | **Counts too:** roots required, declarations accepted, groups that it declined, and what depends on them |

## 14. After steps I21 and I22's first part (24 December)

Figures: `doc/reports/REPORT-I21.md` sections 5 and 7, `doc/reports/REPORT-I22.md` section 2, and `doc/REVIEW-LEAN-THROUGH-413.md`.

| Question | Options | Choice |
| --- | --- | --- |
| What lands one after another | All; the changes near the root | **C6's first part, G17's first part, I22's later parts, C6's second part, G17's second part,** as they are ready. The combined test of A12 and G17 comes with G17's second part or after it |
| M12, V28, I23, the rest of C6 | In that queue; as they are ready | **As they are ready.** V28 touches the validator and I23 the audit's checks, and each waits for a gap |
| The place of the comparison of the memos | The build job; the audit job | **The build job,** as step I21 left it. In nine builds since, it ended 24 to 38 seconds before the audit |
| By what figure two layouts are compared | The clock; seconds of work | **Both,** with the number of common modules and the wait for other jobs. The clock says whether people wait less, and the work whether the change is to blame. A rule names its figure beforehand (I23) |
| Dividing `Search` for shorter rebuilds | Divide; leave | **Leave.** 640 of the 646 modules above it would still be above the search. What shortens a rebuild is that the files above are modules too, and until then no figure improves. Whether to go on there is decided when I22 has measured its three edits |
