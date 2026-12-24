# Coordinating CLeaP

Read [the work streams](doc/STREAMS.md) and the relevant task brief before
assigning work. One coordinator manages separate threads and worktrees for
Lean, Cubical Agda (CA), compilation of univalent transport (CU) and foundations.
Keep Lean moving independently. The original Agda pilot is complete.
The [nine Lean assignments](doc/TASK-LEAN-AFTER-451.md) have landed.
Read the [Lean review](doc/REVIEW-LEAN-THROUGH-474.md) and follow
[STREAMS](doc/STREAMS.md#lean-work-after-rep1) for future assignments.
CA8, CA9A–C and CAF1 have landed and been reviewed. Start CA10A, CA10B,
CA10C, CA10D, CA10E, CA10F, CA10G and CAF2 concurrently under the
[assignment and ownership plan](doc/STREAMS.md#agda-after-the-joint-review).
Use one worktree, branch and PR per assignment. None waits for another.
Keep shared files stable. Coordinate benchmark slots and join the results
after review. Keep all primary proofs in the compatible core.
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
