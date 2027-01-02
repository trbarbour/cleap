# Coordinating CLeaP

Read [the work streams](doc/STREAMS.md) and the relevant task brief before
assigning work.

**Latest Lean assignments after #1763** · [Review](doc/REVIEW-LEAN-AFTER-1763.md) · [24 briefs](doc/TASK-LEAN-AFTER-1763.md#dispatch) · [Checkpoint](doc/HANDOVER-LEAN.md#current-checkpoint-after-1763)

LU15, M233–241 and REP226–239 start independently on #1809. Reserve LU15 for usability. Prioritise M233–235, M238, REP226–229 and REP232. Claude checks local owners, schedules and integrates. Preserve #1806 and #1813. Follow CHECKS rule 5. This supersedes previous Lean start lists.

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
Use the [Agda plan](doc/STREAMS.md#agda-after-ca39) and [CA40 briefs](doc/TASK-AGDA-CA40.md#dispatch).
CA40A–L and CAF27 can start independently on #1812. CA40M–P need
their named landings. Retain outstanding CA39 owners. Keep new studies private.
The programming agent (Codex) chooses CA concurrency and merges the review.
Stagger full checks and reserve exclusive timing slots across streams.

Reserve one Codex thread for [Agda usability and documentation](doc/TASK-AGDA-CAU1.md).
Keep it assigned across CA rounds. Check the current owner before dispatch.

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
