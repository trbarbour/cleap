# Coordinating CLeaP

Read [the work streams](doc/STREAMS.md) and the relevant task brief before
assigning work. One coordinator manages separate threads and worktrees for
Lean, Cubical Agda (CA), compilation of univalent transport (CU) and foundations.
Keep Lean moving independently. The original Agda pilot is complete.
Keep existing Lean PRs and CI repairs with their owners. All ten #526
assignments have PRs. Follow the [Lean dispatch plan](doc/STREAMS.md#lean-after-526)
and [local briefs](doc/TASK-LEAN-AFTER-526.md) before starting more.
Start I34 and M26 locally. Pace submissions by measured integration cost. Keep timing slots exclusive across streams.

Keep Agda PRs, fixes and reviews with their owners. Keep upstream drafts unsent.
Prioritise the CA11J stack and the CA13 and CAF5 backlog. Offer only CA14A and
CA14B to spare threads locally at #528. Park completed work without pushing.
Use the [Agda dispatch plan](doc/STREAMS.md#agda-during-the-ca13-backlog) and
[release checkpoints](doc/TASK-AGDA-AFTER-528.md#when-to-start) before submission
or starting reserves. Coordinate capacity and timing across both streams.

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
