# Report: step I35 (bounded batches with recursive subdivision)

25 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-I35.md` · Model, tests and replay `scripts/i35/` · Trace `doc/trace/I35.md` · Recorded revision 7069dcc

Offline only. The queue, CI, the routing, the protection and the integration rules are unchanged. GitHub was only read. Section 3 and `scripts/i35/landing.py` are by the author of step I27; the rest is by the integrator.

## Answer

**In a busy round batches would help a great deal, but the way to land them safely on GitHub isn't shown yet. I recommend to keep landing one change at a time for now, and to authorise the hosted rehearsal of the appendix. Tim decides.**

- **Batches do form, when many changes wait.** The round of 24 December, 45 changes with up to 22 ready at once, was replayed. Batches of changes with no file in common, Lean and Agda together, cut the median wait from 147 minutes to 45, and the runs from 45 to 23. (As recorded, one at a time, it was 137.) A size of 4 gives nearly all of it: 51 minutes.
- **Under the rules of step I8 none forms**, again: 0 of 535 pairs that were ready together. So the gain rests on rules that Tim would have to change (section 1).
- **It pays only while few changes fail on the newer `main`.** Of 44 refreshed heads in this round none did, though one change (#528) had to be mended before its turn; in the days before it was 2 of 68 (`REPORT-I27.md`). At 5% the replay still saves about a third of the median wait, at 10% nothing.
- **An idle queue gains nothing**, and there a wait of 5 minutes for company costs 5 minutes.
- **The landing is the obstacle.** One merge of a candidate pull request moves `main` in one step. But today's protection doesn't refuse it if somebody else landed in between, and GitHub doesn't document whether a stricter setting surely would (section 3). Every single landing has this gap today. The brief rules out a deployment that leaves it open.

*Recorded* figures are GitHub's times and the queue's records. *Replayed* ones apply the model to them. *Modelled* ones are made-up traffic.

## 1. Would batches form?

### 1.1 The recorded round

`scripts/i35/replay.py` takes the 45 changes from #474 to #529 that needed a suite (20 Lean, 23 Agda, 2 both), with the time when each could be chosen, what its run took and what the queue spent around it. No record was missing. Documents landed beside the queue and are left out. Size 8 and a wait of 5 minutes, unless the line says otherwise. The last lines are cumulative, from "but for the shared lists" on.

| Rule | Runs | Changes for each | Batches (size×number) | Wait: median / 95% / longest | Within 45 | Landed per busy hour | Runner min each |
|---|---:|---:|---|---|---:|---:|---:|
| as it was | 45 | 1.0 | 1×45 | 137 / 268 / 278 | 9 | 5.4 | 27 |
| one at a time | 45 | 1.0 | 1×45 | 147 / 260 / 281 | 8 | 5.4 | 27 |
| I8 as written: two Lean changes | 45 | 1.0 | 1×45 | 147 / 260 / 281 | 8 | 5.4 | 27 |
| no common file, Agda changes only | 28 | 1.6 | 8×1, 6×2, 1×25 | 84 / 130 / 137 | 12 | 7.4 | 15 |
| no common file, Lean with Lean and Agda with Agda | 27 | 1.7 | 8×1, 6×1, 5×1, 2×2, 1×22 | 67 / 118 / 128 | 12 | 7.6 | 15 |
| no common file | 23 | 2.0 | 7×1, 6×1, 5×1, 4×1, 3×1, 2×2, 1×16 | 45 / 76 / 80 | 22 | 8.8 | 17 |
| ... but for the shared lists | 20 | 2.2 | 8×1, 7×1, 6×1, 4×1, 3×2, 1×14 | 43 / 67 / 77 | 24 | 9.4 | 15 |
| ... and stacks in one batch | 19 | 2.4 | 8×1, 7×1, 6×1, 4×2, 3×1, 1×13 | 42 / 62 / 71 | 25 | 9.7 | 14 |
| ... and entries in the audit's lists | 16 | 2.8 | 8×1, 6×2, 4×1, 3×3, 2×3, 1×6 | 37 / 58 / 60 | 30 | 10.6 | 15 |
| bound: whatever git merges | 17 | 2.6 | 6×3, 5×1, 4×1, 3×1, 2×4, 1×7 | 35 / 47 / 52 | 40 | 10.4 | 15 |

Waits are in minutes, from the latest readiness. The serial line differs from the record because the replay always takes the oldest change, and the integrator had put a few first.

What each relaxation buys:

| Relaxation of today's rules | Median wait | What Tim would be accepting |
| --- | ---: | --- |
| None (I8) | 147 | |
| Agda changes may share a run | 84 | I8 left Agda out, as having no Lean build to share |
| Like with like; and a study's own new directory under `scripts/` no longer keeps its change out | 67 | The exception that `REPORT-I27.md` proposed (`own_directories`) |
| Lean and Agda together | **45** | What was declined on 24 December for two, now for more |
| Members may add to the same shared lists | 43 | Little in this round: 2 minutes, three runs fewer |
| A change may stand behind the one it was built on | 42 | The longest wait falls from 77 to 71 |
| Members may add entries to `Audit/Library.lean` and `Audit/Registration.lean` | 37 | These files are audit policy. **I don't recommend it** for 5 minutes |
| Whatever git merges, near-root and workflow changes included, no wait | 35 | A bound, not a proposal |

The largest steps need no shared file at all. "No common file" is the smallest useful rule, and the one I would try first.

**Why I8 and I27 saw nothing or little.** I8 asked for two *Lean* changes. Of the 535 pairs that were ready together here, 187 aren't that. In 346 others one change belongs to a class that I8 excludes, and the last two share a generated list. I27 asked for one Lean and one Agda change, in a round of 18, so two Agda changes never counted. Neither had 22 changes waiting at once. Readiness matters and not neighbourhood: 455 of this round's 990 pairs were never ready together.

**Tested alone** under "no common file" are 11 changes: 7 touch the audit's files, 2 change the workflow, 1 the Agda check, and 1 is near the root (#524, 299 modules).

### 1.2 The batches really merged

`scripts/i35/trees.py` took the *widest* rule (the line with 37 minutes) and made each of its 16 batches in git: the exact heads merged in order, then the tree's own `lake exe inventory --write`, as the queue does today.

| Batch | Lists that several members touch | Conflicts for GitHub's merge | Opposite order |
|---|---|---|---|
| 474 | - | - | - |
| 479 | - | - | - |
| 483 + 482 + 480 | InventoryExamples.lean, AuditAllImports.lean | - | same tree |
| 485 + 486 + 488 + 491 | - | - | same tree |
| 487 + 484 + 489 + 493 + 495 + 496 | InventoryExamples.lean, AuditAllImports.lean | InventoryExamples.lean, AuditAllImports.lean | same tree |
| 490 + 492 + 498 | InventoryExamples.lean, Library.lean, AuditAllImports.lean, E3CompanyV5.lean, E3CompanyV7.lean, CleapTests.lean | - | - |
| 499 + 500 | - | - | same tree |
| 497 + 503 | - | - | same tree |
| 504 | - | - | - |
| 505 + 506 + 508 + 509 + 511 + 510 | InventoryExamples.lean, AuditAllImports.lean | - | same tree |
| 516 + 515 + 518 + 519 + 520 + 517 + 507 + 521 | InventoryExamples.lean, AuditAllImports.lean | InventoryExamples.lean, AuditAllImports.lean | same tree |
| 523 + 494 | - | InventoryExamples.lean, AuditAllImports.lean | same tree |
| 524 | - | - | - |
| 513 + 514 + 522 | InventoryExamples.lean, Library.lean, AuditAllImports.lean, E3CompanyV5.lean, E3CompanyV7.lean, E9Tests.lean, CleapTests.lean | InventoryExamples.lean, AuditAllImports.lean | - |
| 529 | - | - | - |
| 528 | - | - | - |

- No conflict was left to resolve by hand. What GitHub's merge can't do in the generated lists, the program rewrites.
- Every line that a member adds to a shared list is there, no import is there twice, and no head brought somebody else's change along.
- The opposite order gives the same tree wherever no member stands on another.
- After the last batch every file but the documents is exactly as `main` had it after the round.

So these trees exist and are complete. **They weren't compiled**; that would have been 16 full runs. This round shows what that leaves open: #528 merged cleanly with #516 and no longer compiled. Its thread mended it before its turn. Had the two met in a batch, it would have been a red run and a split.

A generated list that the program rewrites is text that no member's reviewer has seen. The queue's rule for refreshes covers it: the program of that very tree must reproduce it. Everything else in a candidate must be git's own merge, or the candidate isn't formed.

## 2. The scheduler

`scripts/i35/batch.py` is offline by construction. It knows a host only through four functions (`Hub`), and the only implementations are models. Its state is a fold over a journal. The decision is a pure function of the state, one observation and the clock. Every effect is announced in the journal before it is asked for.

| State | What is seen | Next |
| --- | --- | --- |
| Idle | an entry can go, and the batch is full or the oldest entry's deadline has passed | form a batch, freeze its order |
| | an entry can go, neither of these | wait for the deadline: the oldest entry's readiness plus the limit |
| A group is pending | `main` is green and the last landing is reconciled | build it on the current `main`, without what was withdrawn, lacks what it needs, or with a new head no longer fits |
| Built | nothing changed | announce and start one run |
| Before the merge, at any time | `main`, a head, a review, a readiness or the rules changed | give the candidate up, build the group again |
| Tested | green, every named check, this very commit | announce, merge once |
| | a check failed, two or more members | split at ⌊n/2⌋, the older half first |
| | a check failed, one member | back to its owner, with the base and the run |
| | a transient failure of known cause | the same candidate once more; the second time halt |
| | cancelled, a check missing, unknown | halt, no more jobs |
| Merge asked for | refused, and something had changed | give the candidate up, build again |
| | refused, and nothing had changed | halt |
| | no answer, and `main` has the candidate | record the landing |
| | no answer, and all is as it was | ask again |
| | no answer, and something changed | halt |
| Any | `main` red, or a landed change not shown as merged after 5 minutes | halt |

**Bound.** A batch of n is a binary tree with at most n leaves, in which every inner node has two children. So there are at most 2n − 1 tests if nothing goes stale and nothing is retried. Work from stale candidates comes on top.

**Tests.** `scripts/i35/test_batch.py`, 21 tests in about 7 seconds. After every history a judge checks that each move of `main` goes from the tested base to the tested commit after a green run, that each change is on `main` once, and that none is lost.

| The brief asks for | Test | Result |
| --- | --- | --- |
| Empty queue, deadline tie, ninth arrival, withdrawal, expired next batch | `test_filling` | as required; no arrival moves the deadline |
| Restart | `test_crashes`, `test_journal` | a crash before and after every journal line and effect of three histories: the same tests and landings, none twice. One kind of point needs a person: the refusal got lost and `main` had moved |
| Eight pass | `test_eight_pass` | one run, one move |
| Only F fails | `test_only_f` | ABCDEFGH, ABCD, EFGH, EF, E, F, GH; then ABCD, E, GH have landed |
| All eight fail | `test_most_tests` | 15 runs; also every set of faulty changes among up to seven |
| A and B fail only together | `test_interactions` | A lands, B fails on the new base. All 1,024 combinations of clashing pairs and single faults on four changes: `main` is never faulty, and nothing is returned that would pass there |
| B hides A's fault | `test_masked` | **it lands, and no evidence shows it** (below) |
| Odd sizes, several failures, dependants | `test_odd_and_dependent` | a dependant is never tested without what it needs, and keeps its age |
| Stale green, changed review | `test_stale`, `test_evidence`, `test_rules_change`, `test_new_head_new_class` | five kinds of change, before every step: never a landing on old evidence. A member whose new head may only go alone, or no longer fits, leaves its group |
| A change during the merge request | `test_race` | another landing is shut out if the host pins the base, **not** if it pins only the head, as GitHub does; a withdrawn review by neither |
| Lost answer, red `main`, conflict | `test_crashes`, `test_red_and_reconciled`, `test_conflict` | as in the table above |

**What a test of the tip can't see.** If A fails alone and B hides it, the batch is green. `main` is right, but the commit "`main` with A" in its history is not. So three controls of today can't be waived: each change's own full run on its own head, its own review, and that nothing goes before what it was built on. The own run was made on an older `main`, so a fault that only the newer one brings out, and that a companion hides, stays unseen. **Whether that is acceptable is Tim's decision.** Testing every prefix would show it, and would cost the runs that a batch saves.

## 3. How a batch could land in one step

**A batch can land in one step, as one merge of an aggregate pull request. Whether GitHub can also stop another landing from slipping in between is not settled by its documentation.** "Require branches to be up to date" (strict checks) is the one setting of today's landing route that could do it. It would need two things: administrators no longer exempt, and an answer to one undocumented question, which only a rehearsal can give. Until then the race stays open for a batch, exactly as it is for each single landing today. It is noticed and stops the queue; it isn't prevented.

Four labels are used below. **Documented**: GitHub says so. **Read**: seen in this repository's settings or history. **Simulated**: true of the model, on real local Git. **Unknown**: none of these. Nothing here was demonstrated on GitHub. The documentation was read on 24 and 25 December through copies that the fetching service had stored: protected branches and merge queue from 16 December, the others from October to December. The part of the REST page on the merge endpoint itself was cut off in every copy, so what is said of its fields rests on the queue's own requests, I8 and I27, and [somebody's notes](https://github.com/ilteoood/pr-watchdog/issues/29) on its newer asynchronous form, which name no field for the base either. Whoever runs the rehearsal should read that section first.

### 3.1 The account and its settings

Read through the API on 24 December, 23:55 UTC.

| Setting | Value | What follows |
| --- | --- | --- |
| Owner | a personal account; the repository is public | GitHub's own merge queue isn't available: it needs a repository owned by an organization ([documentation](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/configuring-pull-request-merges/managing-a-merge-queue)) |
| Required check | `all green`, only from GitHub Actions (app 15368) | A status that somebody else sets under that name doesn't count |
| Strict (up to date) | **off** | A head may be merged into a `main` that its checks never saw |
| Administrators | **exempt** (`enforce_admins` off) | The queue's token has administrator rights, so no rule above binds it |
| Pull request | required, with 0 approvals; no stale dismissal, no code owners | GitHub enforces no review. Reviews are the integrator's own rule |
| Signatures, linear history, resolved conversations | not required | A merge commit is allowed |
| Force push and deletion of `main` | forbidden | `main` only grows |
| Rulesets | none | |
| Merge, squash, rebase | all allowed; auto-merge off | |
| Actions permissions, bypass lists | **unknown**: not readable from here | |

### 3.2 Does "up to date" close the race?

| Question | Answer | Basis |
| --- | --- | --- |
| Does "behind" mean that the head must contain `main`'s tip? | Yes. The branch "must be up to date with the base branch before merging", by merging or rebasing the base into it | Documented: [protected branches](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/managing-protected-branches/about-protected-branches), [troubleshooting](https://docs.github.com/en/pull-requests/how-tos/merge-and-close-pull-requests/troubleshooting-required-status-checks) |
| Is it judged in the same step as the merge? | **Unknown.** I found no statement by GitHub either way. | See below |
| Does our token bypass it? | Yes, as things stand: the restrictions don't apply to administrators unless "Do not allow bypassing the above settings" is on | Documented, same page. Not tried |
| What would it do to today's queue? | Little. See 3.3 | Read |

What is known of the merge request itself: it pins the head and has no field for the base ([endpoint](https://docs.github.com/en/rest/pulls/pulls#merge-a-pull-request); the queue's own requests use `sha`). It is known to answer 405 "Base branch was modified. Review and try the merge again." when `main` moves meanwhile ([a report](https://github.com/tenishai/gojira/issues/164) of a push during a merge; [another](https://github.com/orgs/community/discussions/24462), for which GitHub's staff named a different cause). That suggests that the write itself is conditional on the `main` that the host has just read. It doesn't say whether the rules were judged on that same `main`.

So the model has both readings. Where another landing comes, and what happens (`scripts/i35/landing.py`, simulated):

| Way to land | Between the last look and the request | While the rules are judged | After the merge is made |
| --- | --- | --- | --- |
| Reference: Git's update that names the expected base | refused | refused | refused |
| Aggregate pull request, today's protection | **untested tree lands** | **untested tree lands** | refused |
| The same, strict, administrators exempt | **untested tree lands** | **untested tree lands** | refused |
| Strict for everybody, judged earlier than the write | refused | **untested tree lands** | refused |
| Strict for everybody, judged on the `main` that is written | refused | refused | refused |
| Fast-forward of `main` to the tested commit | refused | refused | refused |
| One merge after another | part of the batch lands | part of the batch lands | part of the batch lands |

- **Strict alone changes nothing**, because our token is exempt. A proposal must turn on both settings, or neither.
- **With both, the window shrinks in any case**, from "last look to answer" to at most what happens inside GitHub. On the better reading it is gone.
- **A second closed way exists: a fast-forward.** An update of `main` that must be a fast-forward can't land on a moved `main`. [Documented](https://docs.github.com/en/rest/git/refs) for the API (`force` false), and tested here with a real `git push` to a local repository. GitHub says that commits may be "pushed directly to the protected branch" once their checks passed, and that pushing a hand-made merge fails if stale dismissal or last-push approval is on. Neither is on here. So it might work even without a bypass, and REPORT-I27 section 3 was too certain when it said that the protection forbids it. Whether the pull request rule lets such a push through is **unknown**. The brief rules out direct pushes as a production solution, and I don't recommend one. A plain fast-forward to the tip also puts every untested combination on `main`'s first-parent line, where `scripts/main_checks.py` would look for a run of each.

### 3.3 What both settings would change today

- **Lean and Agda landings: nothing.** The queue already brings each head up to date. Of 239 merges since 21 December, 220 contained `main`'s tip. Of the 19 that didn't, 17 were documentation only. The other two are from 21 December (#275, #279).
- **Documentation: one more short run now and then.** These 17 would have needed a refresh first. The checks of such a pull request take 39 seconds at the median (53 of them since 23 December). While a batch is being tested, a documentation landing would also make its candidate stale. Today it does that too, by the queue's own rule.
- **Tim's own merges by hand** would wait for `all green` and a refresh like everybody's. An emergency would need the setting changed first.

This is worth deciding apart from batching, since it guards single landings just as well.

### 3.4 The ways compared

| | Aggregate pull request | GitHub's merge queue | GitHub's stacked pull requests | Git's conditional update |
| --- | --- | --- | --- | --- |
| Available here | yes | **no**, an organization is needed | probably; personal repositories aren't mentioned (unknown) | only as a direct push |
| One step of `main` | yes | a group within the merge limits | documented as "a single atomic operation", but the [troubleshooting page](https://docs.github.com/en/pull-requests/how-tos/merge-and-close-pull-requests/troubleshooting-stacked-pull-requests) says that after a failure the lower ones "remain landed" | yes |
| Full tests for n changes | 1, besides each change's own run | one for each entry's group: the merge limits govern landing, not builds | n, one for each prefix; they can run side by side | 1 |
| The changes' exact heads | kept | depends on the merge method | **not kept**: a stack needs a linear history, so each head is rebased on the one before and on `main` ([reference](https://docs.github.com/en/pull-requests/reference/stacked-pull-requests)) | kept |
| When one fails | the splitter decides | that one is removed, and those behind it are built again | it and those above it stay | the splitter decides |

**Stacked pull requests** are new since the brief's sources (public preview on [30 July 2026](https://github.blog/changelog/2026-07-30-stacked-pull-requests-are-now-in-public-preview/)). They don't meet the question of this study, which is one test for a batch. They buy time instead of runs: n prefixes are tested at once, so whatever part lands is a tested prefix, and the weakness of testing only the tip disappears. The price is n full runs on each attempt, new heads for every change, and 20 jobs at a time on a free account or 40 on Pro ([limits](https://docs.github.com/en/actions/reference/limits)). I'd note them as the alternative to compare if a batch's masking risk is judged too high.

**Merge methods** (simulated in `test_methods`). Only a merge commit works. A squash or a rebase of the candidate gives `main` the same files, but none of the changes' commits. GitHub then has no reason to mark them as merged, and who wrote what is lost.

### 3.5 What is guaranteed, and by whom

| Danger, after the last look | Enforced by GitHub | Left to the integrator |
| --- | --- | --- |
| The candidate's branch moves | yes: the request pins its head | |
| Another landing | no today; with both settings partly or wholly (3.2) | one writer at a time; read the result; stop at an incident |
| A change's head moves | no, and no path can | The tested head lands, never the newer one. The change stays open and goes to a person |
| A review is withdrawn, or a hold is set | no: no approval is required | It lands. The window is that of one request. Only an agreed freeze closes it |
| Failed or missing checks | only for those who aren't exempt | the queue reads the verdict itself |

A moved head and a withdrawn review can't be shut out on any path, the reference included: a review isn't part of what Git compares. I count that as acceptable, as today, because the window is one request long and nothing unreviewed lands.

**Atomic here means every published tip of `main`, not every commit.** The aggregate merge is one step on the first-parent line, from a tested tree to a tested tree. The n − 1 combinations in between are reachable through its second parent and are never tested. So:

- revert the aggregate merge with `git revert -m 1`, which takes back the whole batch; one change of it can be reverted by its own merge commit, but that result needs a test of its own;
- use `git bisect --first-parent`, which stops at the batch; a search inside it may meet a combination that doesn't build;
- this is a change of policy: today each step of `main` is one change that was tested at its place. **Tim's decision.**

### 3.6 Reviews, attribution and what gets reported

- **GitHub closes the changes as merged when their commits become reachable, "even if branch protection rules on that pull request were not satisfied"** ([indirect merges](https://docs.github.com/en/pull-requests/reference/pull-request-merges)). So "merged" there proves nothing about review. The journal has to hold, for each change: number, author, head, receipt of its review, the candidate, the run and the landing. No indirect merge has been seen in this repository yet.
- **What may be called merged** (`reconcile`, tested on every state that GitHub can show): the recorded head is in the landing commit, that commit has exactly the parents (base, tip) and the tested tree, and GitHub marks the change as merged. A closed change alone is never enough. One that stays open is waited for, and one whose branch moved on goes to a person.
- **A lost answer** (`landing_of`): `main` is read first. The commit that brought the tip is found even if others landed since, and a second request is refused at the last look.
- **The required check** binds to the candidate's head. The test merge that CI checks out has the tip's tree as long as the base hasn't moved.
- **Token and workflows.** A pull request opened with a workflow's own token starts no runs. The queue's token isn't one, as I8's rule and every landing since show.

### 3.7 What a batch costs in runs

For n changes that pass, with today's checks of each change kept:

| Runs of `ci.yml` | One at a time | One batch |
| --- | ---: | ---: |
| Each change's own | n | n |
| On the refreshed head, or the candidate | n | 1 |
| On `main`, after landing | n | 1 |

At best this saves 2(n − 1) runs, before splits. Three things would have to follow a batch in the integrator: `main_checks.py` and `merge-log.py` name a landing by the one number in its subject, so a batch would show as its candidate; `integrate.py` records "Landed" on one pull request; and the store of a tested tree is published under the pull request's number. The routing needs no change: it takes the whole difference to `main`, so it already asks for the union of the changes' suites.

GitHub's merge queue would in addition need `merge_group` in `ci.yml`, which listens to `push`, `pull_request` and a manual start only.

### 3.8 Recommendation for landing

1. **No deployment of batches on today's protection.** The brief asks for no required race to be left open, and this one is.
2. If section 5 finds the gain worthwhile, **ask Tim for the hosted rehearsal below**. Its first test alone settles the unknown.
3. Apart from batching, **Tim may want strict checks for everybody**, for the reasons in 3.3. It is his setting, and the rehearsal should come first.

## 4. Would it be faster?

### 4.1 The recorded round, varied

These lines use the widest rule of 1.1. With "no common file" the median is 74, 59, 51 and 45 minutes for sizes 2, 3, 4 and 8.

| Size and wait (rule: all relaxations) |  Runs | Changes for each | Batches (size×number) | Wait: median / 95% / longest | Within 45 | Landed per busy hour | Runner min each |
|---|---:|---:|---|---|---:|---:|---:|
| 1, 5 min | 45 | 1.0 | 1×45 | 147 / 259 / 263 | 8 | 5.4 | 27 |
| 2, 5 min | 25 | 1.8 | 2×20, 1×5 | 66 / 118 / 121 | 10 | 8.1 | 23 |
| 4, 5 min | 17 | 2.6 | 4×7, 3×3, 2×1, 1×6 | 41 / 58 / 65 | 26 | 10.2 | 16 |
| 8, 0 min | 18 | 2.5 | 8×1, 6×2, 5×1, 4×1, 2×3, 1×10 | 37 / 58 / 60 | 32 | 10.1 | 15 |
| 8, 1 min | 18 | 2.5 | 8×1, 6×2, 4×2, 2×4, 1×9 | 39 / 60 / 62 | 31 | 10.1 | 16 |
| 8, 5 min | 16 | 2.8 | 8×1, 6×2, 4×1, 3×3, 2×3, 1×6 | 37 / 58 / 60 | 30 | 10.6 | 15 |
| 8, 10 min | 16 | 2.8 | 8×1, 7×1, 6×1, 5×1, 4×1, 3×1, 2×2, 1×8 | 38 / 55 / 58 | 34 | 10.7 | 14 |

| What is assumed of a batch's cost | one at a time: median, last | all relaxations | saved |
|---|---|---|---:|
| as above | 147, 623 | 37, 597 | 110 |
| nothing for company | 147, 623 | 24, 597 | 123 |
| 3 min for every further member | 147, 623 | 56, 597 | 91 |
| 5 min for every further member | 147, 623 | 98, 597 | 50 |
| twice the extra compiling | 147, 623 | 39, 597 | 109 |
| 10 min for every further member | 147, 623 | 203, 638 | -56 |

| Chance that a change fails on the newer main | one at a time: median, runs | batches of 8: median, runs, slower than serial |
|---|---|---|
| 0% | 147, 45 | 37, 16, 0% |
| 2% | 145, 44 | 55, 18, 2% |
| 5% | 142, 43 | 89, 22, 20% |
| 10% | 138, 42 | 149, 30, 48% |
| 20% | 136, 41 | 232, 42, 88% |
| 30% | 134, 40 | 306, 51, 100% |

- **What a batch is assumed to cost.** Its run takes as long as its longest member's, plus what each other member's own run took beyond the shortest of its suite (Lean 6.4 minutes with a median of 8.3, Agda 6.2 with 7.2). Around it the queue spends what it did for the slowest member, and one minute more for each further one. That minute is a guess. At 5 minutes the saving halves, and before 10 it is gone.
- **Failures.** 40 draws for each line. The red runs are counted. In both schemes a failed change goes back to its owner and doesn't return.
- **The day doesn't get shorter** (623 to 597 minutes), because the last changes arrived late. What shrinks is the queue.

### 4.2 Made-up traffic

`scripts/i35/perf.py`: 48 changes, 12 draws. One landing takes 11 minutes all told, and each further member a minute more. *Sparse* is one change every 25 minutes, *bursty* is twelve every two hours, *saturated* is all at once.

| Traffic | Size, wait | Wait: median / 95% / longest | Landed per busy hour | Runs per landing |
|---|---|---|---:|---:|
| sparse | 1, 0 min | 11 / 30 / 50 | 5.5 | 1.00 |
| sparse | 2, 0 min | 11 / 21 / 29 | 5.8 | 0.93 |
| sparse | 4, 0 min | 11 / 21 / 23 | 5.9 | 0.92 |
| sparse | 8, 0 min | 11 / 21 / 23 | 5.9 | 0.92 |
| sparse | 8, 1 min | 12 / 22 / 24 | 6.0 | 0.90 |
| sparse | 8, 5 min | 16 / 21 / 23 | 6.6 | 0.81 |
| sparse | 8, 10 min | 21 / 23 / 25 | 7.4 | 0.71 |
| bursty | 1, 0 min | 85 / 148 / 162 | 5.5 | 1.00 |
| bursty | 2, 0 min | 42 / 73 / 77 | 8.8 | 0.58 |
| bursty | 4, 0 min | 33 / 45 / 48 | 13.8 | 0.33 |
| bursty | 8, 0 min | 26 / 35 / 38 | 17.1 | 0.25 |
| bursty | 8, 1 min | 27 / 35 / 39 | 17.5 | 0.24 |
| bursty | 8, 5 min | 22 / 31 / 39 | 22.2 | 0.17 |
| bursty | 8, 10 min | 22 / 31 / 32 | 22.5 | 0.17 |
| saturated | 1, 0 min | 264 / 506 / 528 | 5.5 | 1.00 |
| saturated | 2, 0 min | 144 / 276 / 288 | 10.0 | 0.50 |
| saturated | 4, 0 min | 84 / 168 / 168 | 17.1 | 0.25 |
| saturated | 8, 0 min | 54 / 108 / 108 | 26.7 | 0.12 |
| saturated | 8, 1 min | 54 / 108 / 108 | 26.7 | 0.12 |
| saturated | 8, 5 min | 54 / 108 / 108 | 26.7 | 0.12 |
| saturated | 8, 10 min | 54 / 108 / 108 | 26.7 | 0.12 |

| Saturated, 8 and 5 min | Batches: wait, landed per busy hour, runs per landing | | | One at a time: wait, landed per busy hour, runs per landing | | |
|---|---|---:|---:|---|---:|---:|
| nothing fails | 54 / 108 / 108 | 26.7 | 0.12 | 264 / 506 / 528 | 5.5 | 1.00 |
| 3% fail | 90 / 256 / 330 | 15.5 | 0.30 | 264 / 506 / 528 | 5.3 | 1.03 |
| 10% fail | 210 / 485 / 592 | 7.3 | 0.68 | 275 / 506 / 528 | 4.9 | 1.11 |
| 10% fail, next to each other | 104 / 278 / 278 | 9.5 | 0.45 | 264 / 506 / 528 | 4.9 | 1.12 |
| 25% fail | 330 / 689 / 802 | 3.6 | 1.38 | 264 / 506 / 528 | 4.2 | 1.31 |
| 25% fail, next to each other | 86 / 428 / 442 | 5.4 | 0.85 | 253 / 506 / 528 | 4.1 | 1.33 |
| 1 pair in 200 clashes | 121 / 404 / 570 | 6.9 | 0.69 | 253 / 506 / 528 | 4.9 | 1.12 |
| 1 pair in 50 clashes | 188 / 666 / 846 | 2.9 | 1.70 | 209 / 495 / 528 | 3.8 | 1.44 |
| two changes in three fit | 116 / 237 / 283 | 12.1 | 0.40 | 264 / 506 / 528 | 5.5 | 1.00 |
| one in three fits | 187 / 352 / 403 | 8.1 | 0.64 | 264 / 506 / 528 | 5.5 | 1.00 |
| one in ten fits | 227 / 440 / 493 | 6.5 | 0.83 | 264 / 506 / 528 | 5.5 | 1.00 |
| one in three fits, 10% fail | 233 / 433 / 511 | 6.1 | 0.88 | 275 / 506 / 528 | 4.9 | 1.11 |
| cold caches: a run of 17 min | 72 / 144 / 144 | 20.0 | 0.12 | 408 / 782 / 816 | 3.5 | 1.00 |
| short of machines: 4 min for every further member | 117 / 234 / 234 | 12.3 | 0.12 | 264 / 506 / 528 | 5.5 | 1.00 |

| Batch of | Tests at 0 / 3 / 10 / 30% | Minutes at 0 / 3 / 10 / 30% | One at a time | Equal at | ... with 4 min each | ... with 8 min each |
|---|---|---|---:|---:|---:|---:|
| 2 | 1.0 / 1.1 / 1.4 / 2.0 | 12 / 13 / 16 / 23 | 22 | 26% | 17% | 7% |
| 3 | 1.0 / 1.3 / 1.9 / 3.3 | 13 / 16 / 23 / 39 | 33 | 21% | 13% | 5% |
| 4 | 1.0 / 1.5 / 2.4 / 4.6 | 14 / 19 / 31 / 55 | 44 | 20% | 11% | 4% |
| 6 | 1.0 / 1.9 / 3.8 / 7.4 | 16 / 27 / 49 / 92 | 66 | 17% | 8% | 3% |
| 8 | 1.0 / 2.4 / 5.0 / 10.0 | 18 / 35 / 67 / 126 | 88 | 16% | 7% | 2% |

- **Sparse:** nothing to gain, and a wait for company is lost time. No wait at all is nearly as good in every kind of traffic, since the next batch fills while one is tested.
- **Who may share matters more than the size.** If only one pair in ten may, eight places gain a sixth.
- **Failures that come together cost less** than as many spread out. Pairs that clash cost the most: with one pair in 50, batches are slower than single landings.
- **Break-even** (last table): with 8 members at a minute each, batches use as much time as single landings when 16% of the changes fail; with 4 members at 4 minutes each, at 11%. The median wait suffers sooner than the total (4.1), because everybody waits for the splitting.
- **No eightfold gain.** The best line is fivefold: all at once, nothing fails, everybody may share.

### 4.3 Not modelled

Early builds, which a batch would need anew; `main`'s own runs, one for each batch instead of one for each change (3.7); that threads might finish at other times; that machines run short, but for one line of 4.2. The service targets are a median of 15 minutes and nine in ten within 45. No line of the replay meets them; the bound comes nearest, with 40 of 45.

## 5. For Tim

**Recommendation: keep serial integration, and authorise the hosted rehearsal** (appendix), in a scratch repository with nothing of CLeaP in it. If its steps R3 to R5 come out well, consider a pilot. If they don't, the answer to batches is no, whatever the gain.

| Decision | Needed for | I recommend |
| --- | --- | --- |
| Hosted rehearsal | everything else | yes |
| Strict checks, administrators included | closing the race, if R4 supports it; it would guard single landings too | after R3 and R4 |
| Several changes in one landing (`CLAUDE.md`, step 1), Lean and Agda together, a study's own scripts allowed | a pilot | only then |
| Untested commits between two tips of `main` | any batch | your call; the tips themselves stay tested |
| A fault that a companion hides (section 2) | any batch | acceptable while each change keeps its own full run |
| Fewer checks before a change counts as ready | nothing here | no. Every check of today is kept, in every figure above |

**The smallest viable pilot:** up to 4 changes, no common file, no wait for company, one batch at a time, one retry, and only when at least 4 changes are ready. Near-root, workflow, toolchain and audit changes go alone. It needs code in `scripts/integrate.py` (forming, the candidate's pull request, a landing record for each member) and in `scripts/main_checks.py` and `scripts/merge-log.py` (several changes in one landing). `batch.py` is a model of that code and not the code.

**Back to one at a time** at the first of these: a landing on another base than the tested one; a landed change that isn't shown as merged, with its author, within 5 minutes; a missing or skipped check; a red `main`; two red batches out of ten; more than 3 minutes of the integrator's time for a further member; a change that lands later than one at a time would have landed it. After ten batches at most it stops, and you see the comparison. I8's stop rule, five candidates, would be stricter.

**Unresolved:** whether the strict setting is judged on the `main` that is written (R4); how fast and how surely members show as merged (R5); how long a mixed batch compiles, which nobody has measured; the chance of failure, for which 2 or 3 in 112 is a small sample.

| Step I8 | Here |
| --- | --- |
| B1 at most two, both ready, nobody held back | up to `size`; holding back is a parameter, and 0 minutes is my recommendation |
| B2 exclusions | kept, but for Agda and a study's own scripts; shared lists, stacks and audit entries measured apart |
| B3 exact heads, merge commits, all gates on the tip | the same for n |
| B4 one push, then close both | one merge of the candidate's pull request; a push isn't a route to production |
| B5 the untested tree in between | n − 1 of them |
| B6 attribution | each member with its head and receipt, in the candidate and in the journal |
| B7 after a failure each alone | halves, the older first, each on what then is `main` |
| B8 red `main` stops everything | the same |
| B9 comparison with serial service | sections 1 and 4: replayed and modelled, no saving that was really made |
| B10 stop rule | above |

## 6. Commands

| Command | Result |
| --- | --- |
| `scripts/i35/run.sh` | the suite, without network or credentials: 21 tests, 33 landing tests, the tables of 4.2; about a minute |
| `scripts/i35/run.sh --round` | sections 1 and 4.1 too, in a full clone with `lake`; six minutes more |
| `scripts/i35/model.py` | a sample journal: eight changes, the sixth fails |
| `scripts/i35/landing.py` | the table of races in 3.2 |
| `MYPYPATH=scripts:scripts/i27:scripts/i35 python3 -m mypy --strict scripts/i35/*.py` | no errors |
| `scripts/check-trace.sh`, `check-forbidden.sh`, `check-guard-order.sh` | pass |

Left to CI: the Lean suite, which runs because files under `scripts/` are new. CI doesn't run these tests, since that would change the workflow.

**What is trusted:** GitHub's times and the queue's records; git's merge as `scripts/integrate.py` calls it; that a change which could be chosen would have stayed ready.

**Differences from the brief:** none in scope. The round of the morning wasn't replayed again; `REPORT-I27.md` has it. The rest of this round, still landing, isn't in the figures.

## Appendix: plan for a hosted rehearsal

Carried out on 25 December, after Tim chose it: [REPORT-I35-REHEARSAL](REPORT-I35-REHEARSAL.md). The plan as it was:

**Place.** A new public repository under the same personal account, since the owner's kind decides which rules exist. A few text files, one workflow whose only required job is `all green`, sleeping 60 seconds. The protection of 3.1, copied and compared field by field. No code, secret or name of CLeaP.

**Identities and permissions.** (a) The integrator: one token limited to that repository, with contents and pull requests to write, and actions to read. (b) A competitor of the same kind, for the other landings. (c) Tim, for the settings only. Neither token gets administration rights. If the account is the owner's, its exemption can't be taken off a token, so the setting must bind administrators.

| Step | What is done | Settles | Passes if |
| --- | --- | --- | --- |
| R1 | Strict off. A lands while B's green head is behind; merge B | the baseline | B lands: the race is real |
| R2 | Strict on, administrators exempt; the same | whether the token bypasses strict | either; it is recorded |
| R3 | Strict on for everybody; the same | that strict refuses a head that is behind | B is refused, with its code and message |
| R4 | As R3, with two candidates on the same base: both merge requests sent together, 200 times, with the start shifted by 0 to 500 ms | **whether strict is judged on the `main` that is written** | never two landings from one base. One counterexample is enough to say no. 200 clean trials bound the rate at about 1.5% (95%) for these shifts, and don't prove it |
| R5 | An aggregate of three changes, merged | indirect merges: whether and how fast each shows as merged, with which author | all three within 2 minutes |
| R6 | R5 with a head pushed after the last look, one branch deleted, and one change closed by hand | the reports of 3.6 | nothing is called merged wrongly |
| R7 | The answer to the merge request is thrown away, then the queue starts again | recovery | one landing |
| R8 | Fast-forward push of a green tip that has an open pull request, by an identity that isn't exempt | whether the pull request rule lets it through | either; it is recorded. It isn't a route to production |

R4 costs about 400 candidate runs of a minute each, two for each trial. They can be prepared side by side.

**Stop** at once if anything reaches another repository, if a setting differs from the copy, or at a result that none of the readings in 3.2 explains. **Clean up**: export the event log and the run list, revoke both tokens, and archive the repository; Tim deletes it. There is nothing to roll back in CLeaP, because nothing there changes.
