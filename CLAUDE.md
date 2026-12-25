# Coordinating CLeaP

Read [the work streams](doc/STREAMS.md) and the relevant task brief before
assigning work. One coordinator manages separate threads and worktrees for
Lean, Cubical Agda (CA), compilation of univalent transport (CU) and foundations.
Keep Lean moving independently. The original Agda pilot is complete.
Keep existing Lean PRs, local assignments and CI repairs with their owners.
Use the [current Lean dispatch plan](doc/STREAMS.md#lean-after-554)
and [briefs](doc/TASK-LEAN-AFTER-554.md). Start unclaimed REP23, M28
and REP25 locally. Pace submissions by measured integration cost and
keep timing slots exclusive across streams.

Keep Agda PRs, fixes and reviews with their owners. Keep upstream drafts unsent.
Prioritise CA11J integration. Preserve [CA14 checkpoints](doc/TASK-AGDA-AFTER-528.md#when-to-start)
and CA15 dependencies. Check local ownership first. Offer CA16B and CA16C
at #559 in up to two additional local slots, including parked branches.
Follow the [Agda plan](doc/STREAMS.md#agda-work-alongside-ca14) and
[handoff rules](doc/TASK-AGDA-AFTER-559.md#dispatch-and-handoff). Park results
without pushing until release. Coordinate capacity across both streams.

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
   establish that the combined Lean sources compile. Documentation-only PRs,
   whose CI run skips the Lean jobs, need no refresh; they merge on review
   once that short run reports `all green`.
4. Immediately before merging, check that both `main` and the PR head still
   match the recorded commits. If either changed, repeat from step 2.
   Coordinate with other writers so no other merge lands during this step.
5. Confirm the merge before taking the next PR. If a PR needs more work,
   take it out of the queue and recheck it against current `main` when ready.
