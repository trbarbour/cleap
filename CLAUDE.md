# Coordinating CLeaP

Read [the work streams](doc/STREAMS.md) and the relevant task brief before
assigning work. One coordinator manages separate threads and worktrees for
Lean, Cubical Agda (CA), compilation of univalent transport (CU) and foundations.
Keep Lean moving independently. The original Agda pilot is complete.
Keep existing Lean PRs, local assignments and CI repairs with their owners.
Use the [current Lean dispatch plan](doc/STREAMS.md#lean-after-654)
and [briefs](doc/TASK-LEAN-AFTER-654.md). All fourteen studies can start
from #675. Check ownership, choose parallelism to fit capacity and reserve
exclusive timing slots. Retire the REP33 search in light of REP32.

Keep Agda PRs, fixes and reviews with their owners. Keep upstream drafts unsent.
All CA20 studies and CAF8 can start locally on the pinned tree in the
[Agda plan](doc/STREAMS.md#agda-after-ca19) and [briefs](doc/TASK-AGDA-CA20.md#dispatch).
Check ownership. Claude chooses parallelism according to capacity. Stagger
full checks, reserve exclusive timing slots and coordinate across streams.
Select CA20G and CA20H for individual landings and recheck affected clients.

The [CA7 and CU0 review](doc/REVIEW-CA7-CU0.md)
settles the CU1 overlap. No separate CU implementation is assigned.
Keep experimental toolchains out of the production build. Tim decides changes
to foundational guarantees, production adoption and external communication.
Use the single integration queue below across all streams.

# Pull request integration

Develop and review PRs in parallel. When authorised to merge, have one
integrator manage a single queue for `main`. Updating every open branch
after each merge can turn a batch of n PRs into O(n²) CI runs.

1. Select one reviewed PR. Leave the other branches alone.
2. Record the current `main` commit. If the selected branch is behind,
   bring it up to date and resolve any conflicts. Record the resulting PR head.
3. Require successful CI for that head integrated with the recorded base.
   Reuse a passing run for the same pair. A clean Git merge alone does not
   establish that the combined Lean sources compile. Documentation-only PRs
   also require the current base. Refresh without waiting for a build store
   and require the short run’s `all green` verdict (CHECKS rule 5).
4. Immediately before merging, check that both `main` and the PR head still
   match the recorded commits. If either changed, repeat from step 2.
   Coordinate with other writers so no other merge lands during this step.
5. Confirm the merge before taking the next PR. If a PR needs more work,
   take it out of the queue and recheck it against current `main` when ready.

Exception, a trial from 25 December 2026: the integrator may test and land up
to four reviewed PRs together, at most ten times, and never Lean and Agda
changes in one batch. Steps 2 to 5 hold for the batch as a whole. The rules
and what ends the trial early are in `doc/CHECKS.md`, rule 5.
