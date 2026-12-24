# Step CA11B: what a demand costs, with a strict reference (24 December)

Source: `doc/TASK-AGDA-AFTER-474.md`, CA11B and its common brief; `doc/REVIEW-AGDA-THROUGH-474.md`, section 3. Report `doc/reports/REPORT-CA11B.md`. Code in `agda/clients/CA11B/`, `agda/test/refused/CA11B/` and `agda/ca11b/`. Shared modules, the other steps' files, `check.sh`, CI and the pin are unchanged.

## Predictions, committed before any clock was read

One node of the tree entered is one unit of work. `demand.py work` prints the numbers. D is the depth of the expensive side, 17, so that it has 2^17 leaves.

1. **The status alone, cheap cut on the left:** the waiting join enters 19 nodes of 262,179, so the run takes about as long as starting the program. With the sides exchanged it enters all but 17, and saves nothing.
2. **The first answer:** 2 nodes when it stands at the front, 54 when a cut left side comes before it, and all when it stands behind 2^17 failures or isn't there. So waiting saves nothing for a late answer or for none.
3. **All numbers, then the status:** the same nodes. The waiting join keeps little alive, since answers are dropped as they are read.
4. **The status, then all answers:** the same nodes. After an exhausted search nothing is gained, and the peak of live memory is that of the strict join. The clock may show up to 15% against it (CA10J saw 10% and 16%).
5. **After a cut on the left, the status, then all answers:** the status comes early, and the total is the same.
6. **The store changes none of these counts.**
