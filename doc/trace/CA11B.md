# Step CA11B: what a demand costs, with a strict reference (24 December)

Source: `doc/TASK-AGDA-AFTER-474.md`, CA11B and its common brief; `doc/REVIEW-AGDA-THROUGH-474.md`, section 3. Report `doc/reports/REPORT-CA11B.md`. Code in `agda/clients/CA11B/`, `agda/test/refused/CA11B/` and `agda/ca11b/`. Shared modules, the other steps' files, `check.sh`, CI and the pin are unchanged.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| An explicit strict join, independent of `Runtime.join` | `Strict`: own text, the runtime's `join` not in scope | `demand.py check`: Agda's Haskell, GHC's signatures, no mention of `join` |
| Compare with CA10C's projection join, both stores | `Engines`, six combinations | `demand.py check`, `measure` |
| Ordered outcome equality, all inputs and budgets | `Reference`, `Agreement.one-outcome` | Core; `refused/CA11B/HastyCut`, `CrossedSides` |
| A behavioural distinction on the backend | Driver `Marked`: notes when a part is entered | Order and counts against the account in `demand.py`, 8,280 runs |
| Replacing `Runtime.join` leaves the control strict | `1-freeze.patch`, `2-join.patch` | `demand.py trial` |
| Other CA10 scripts that assume the old definition | Report, section 6 | All CA10 checks replayed on a changed copy |
| Status, head, first k, values then status, status then rendering | `Demands` | `demand.py measure` |
| Cheap left cut beside a large right side, and swapped | `Trees`: `cut-left`, `cut-right` | `Controls`, `refused/CA11B/CutRightSaves` |
| Fresh identifiers, enough path depth | `Trees`: split supplies, fuel d + 1 | Counts: 2^18 nodes entered on that side |
| Early, late, none, exhausted | `early`, `late`, `empty`, `full` | The same |
| Forced work beside the clock | `Work`, with theorems; `demand.py work` | Model against account, 384 cases |
| Space and status-first regressions | Report, section 5 | `demand.py memory`; paired rounds in `samples.csv` |
| Migration and order of replay | Report, section 6; the two patches | Every script replayed after both |
| Audit classes of PR 481 | `ca11b/roots.txt` | `caf2/run.sh roots` |

## Predictions, committed before any clock was read

One node of the tree entered is one unit of work. `demand.py work` prints the numbers. D is the depth of the expensive side, 17, so that it has 2^17 leaves.

1. **The status alone, cheap cut on the left:** the waiting join enters 19 nodes of 262,179, so the run takes about as long as starting the program. With the sides exchanged it enters all but 17, and saves nothing.
2. **The first answer:** 2 nodes when it stands at the front, 54 when a cut left side comes before it, and all when it stands behind 2^17 failures or isn't there. So waiting saves nothing for a late answer or for none.
3. **All numbers, then the status:** the same nodes. The waiting join keeps little alive, since answers are dropped as they are read.
4. **The status, then all answers:** the same nodes. After an exhausted search nothing is gained, and the peak of live memory is that of the strict join. The clock may show up to 15% against it (CA10J saw 10% and 16%).
5. **After a cut on the left, the status, then all answers:** the status comes early, and the total is the same.
6. **The store changes none of these counts.**

## How they came out

1, 5 and 6 as predicted. 2 as predicted, except that a late answer or none is still found somewhat faster.

**3 was wrong.** The nodes are the same, but the waiting join held twice the memory on every shape with many answers, and was 10% to 22% slower. I had generalised from CA10J's chains. The statuses that are still to be computed pile up, one for each choice. The test for that explanation was to read all the answers and never ask for the status: memory is then flat.

4 held for time. Memory was up to a quarter higher on the branching shapes.

## Decisions, and what was rejected

**Two copies of the search, not one that is generic in the join.** A parameter would add an unknown call to each step, and the reference is meant to cost what today's runtime costs. It does.

**The order of demands is fixed by the output, not by `primForce`.** The driver prints a list of pieces and demands each when the one before it is out. GHC may reorder two demands inside one pure expression, but not across an output. So `Demands` needs no exception for `Agda.Builtin.Strict`.

**The account in Python is one walk and a stopping point.** Copying the lazy evaluation would repeat the reasoning under test.

**A model in Agda, though it can't be linked to the compiled program.** It turns "waiting saves nothing for an exhausted status" from a measurement into a theorem about counts, for every tree.

**CA10B's new records come from a rule, not from the changed program,** which would have agreed with itself.

## Left open

Whether the runtime's `join` changes is Tim's. A list that ends with its own status, for clients that want all answers and then the status. The cause of the few percent for a client that asks for the status first.
