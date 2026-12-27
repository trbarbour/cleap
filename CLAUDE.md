# Coordinating CLeaP
**Agda after CA25** · [CA26 and CAF13](doc/TASK-AGDA-CA26.md#dispatch)
supersede every CA24 and CA25 start list in these instructions and STREAMS.
Fifteen studies start independently on #920. CA26O–T need named landings.
Check ownership and capacity first. Keep #958 with its owner.

Read [the work streams](doc/STREAMS.md) and the relevant task brief before
assigning work.

**Latest Lean assignments after #976** · [Review](doc/REVIEW-LEAN-AFTER-976.md)
and [briefs](doc/TASK-LEAN-AFTER-976.md#dispatch) supersede earlier Lean lists
below. Fourteen studies start independently from #1005. Eight wait for named
landings. Check local owners first.

One coordinator manages separate threads and worktrees for
Lean, Cubical Agda (CA), compilation of univalent transport (CU) and foundations.

**Current Lean assignments** · [Review](doc/REVIEW-LEAN-AFTER-867.md) and
[briefs](doc/TASK-LEAN-AFTER-867.md#dispatch) supersede older Lean start lists
below. Fourteen studies start independently on #926. Seven wait for named
landings. Check existing owners including M82 before dispatch.

Keep Lean moving independently. The original Agda pilot is complete.
Keep existing Lean PRs, local assignments and CI repairs with their owners.
Use the [current Lean dispatch plan](doc/STREAMS.md#lean-after-811)
and [briefs](doc/TASK-LEAN-AFTER-811.md). Fourteen new studies can start from #863.
Seven wait for named landings. Check ownership, including earlier conditional
work, and choose parallelism to fit capacity. Reserve exclusive timing slots.

Keep Agda PRs, fixes and reviews with their owners. Keep upstream drafts unsent.
Use the [Agda plan](doc/STREAMS.md#agda-after-ca24) and [CA25 briefs](doc/TASK-AGDA-CA25.md#dispatch).
CA25A–N and CAF12 can start independently on #926. CA25O–T wait for
their named landings. Check existing owners first. Claude chooses concurrency.
Stagger full checks and reserve exclusive timing slots across streams.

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

Exception, since 26 December 2026: the integrator may test and land up to eight
reviewed PRs together, but never Lean and Agda changes in one batch. Steps 2
to 5 hold for the batch as a whole. The rules and what ends this are in
`doc/CHECKS.md`, rule 5.
