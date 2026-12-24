# Coordinating CLeaP

Read [the work streams](doc/STREAMS.md) and the relevant task brief before
assigning work. One coordinator manages separate threads and worktrees for
Lean, Cubical Agda (CA), compilation of univalent transport (CU) and foundations.
Keep Lean moving independently. The original Agda pilot is complete.
Keep the [#478 assignments](doc/STREAMS.md#lean-after-476) with their owners.
Fill free slots from the [ten independent Lean briefs](doc/TASK-LEAN-PARALLEL-478.md)
under the [dispatch plan](doc/STREAMS.md#independent-lean-work-during-ci).
Use the specified landed baseline. No dependencies on pending heads.
Coordinate benchmark slots across streams. I27 and I29 are offline only.
Keep production and the integration procedure below unchanged.
Keep CA11, CA12 and foundations PRs, CI fixes and review with their owners.
Keep upstream drafts unsent. Dispatch unclaimed CA13A–I and CAF5 concurrently
from the [Agda plan](doc/STREAMS.md#agda-work-from-the-landed-ca11-baseline).
Use the [fixed #500 baseline and ownership rules](doc/TASK-AGDA-PARALLEL-502.md#start-now).
No dependencies on pending work or siblings. Keep proofs compatible, trial
shared changes on disposable copies and reserve exclusive timing slots per
host across streams. Work locally while CI drains. The coordinator controls
the submission queue, refreshes, later comparisons and inventory reconciliation.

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
