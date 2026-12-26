# Step M80: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-754.md`, M80. Tree: ebae4568 with `Cleap/Bridge/M80Support.lean` and `M80Search.lean`. Before this was written the new finder had seen five small requests of `M51Tests`, to see that it
works. The order in which facts are looked at (the oldest first) and the two policies were chosen by the argument in the module.

**The question:** what is gained and lost when a fact also retires because of several others, and what does it cost with all evidence counted?

## The ways

All have 8 rounds, 2,000 simplex steps for each request with step M30's part, and an archive of 1,000 lines. The search for certificates has 2,000 steps of its own. Its vain attempts count in them and in the time.

| Way | What | Active facts |
| --- | --- | --- |
| `dominance` | step M51's finder, the baseline: a new fact pushes out those that follow from it alone | 15, 30, 60 |
| `joint` | after each round, every fact that the other active ones imply together | 15, 30, 60 |
| `later` | the same, but not for the facts that came in this round | 15, 30, 60 |
| `pairs` | this step's finder without the new retirements. It must be the baseline (`loop_pairs`), and shows what the trail costs | 60 |

## The requests

Step M51's sixteen files (161,261 requests), with the ten that only a tree excluded before step M51. And **held out**: `crowded2`, 1,000 new systems with 5 to 7 unknowns, 6 to 9 guards, coefficients up to 9 and
constants up to 40 (seed 80).

## The measures

1. Replies, lost and gained against `dominance` with the same limit, exclusions and solutions apart. Every derivation and point is checked again without Lean. No two runs may contradict each other.
2. The most active facts, the active facts at the end, the lines of the archive, and the lines that are left after a compaction.
3. The derivation of an exclusion: its lines, the rows named, the lines if each reference were written out, and the time of step M23's check.
4. For each retired fact, with 60 active facts: its certificate over the active facts (parts, digits), checked again without Lean. The number of parts if shared facts were not put together. The derivation from its
   certificate on the original rows, against the one from its own line: lines, and that step M23's check accepts it.
5. Compiled time of the finder: three runs of each way, the second in the reverse order, the median for each request. Simplex steps in the rounds and in the search for certificates.

**The rule:** a policy is recommended for a limit if it loses no exclusion against `dominance` with that limit, and either gains some, or needs less time and no more lines in the archive. **Fewer active facts alone
don't count.** Lost solutions are reported beside it. If both qualify, the one with more exclusions, then with less time.

One container, compiled Lean, nothing else running.

## Changes after this was fixed

**The whole run was repeated twice, and only the third is reported.** The first review of PR 848 found that the new finder worked out each of step M51's rounds twice. Looking for the same fault elsewhere, I found
that the compiled `M51Retire.find` runs step M30's search again where the rounds follow. So both sides were charged for repeated work. The new finder now uses each round once, and the baseline `dominance` is step
M51's finder with step M30's search run once (`plain`, proved equal in `plain_same`). A way `m51`, with 60 facts, shows step M51's finder as it is.

The second review found that facts that come and go within one round were missing on the trail. So the counts of retired facts and their proofs were too low, and the time didn't hold the work for them. Now each
round lists the facts as they come (`round`, proved equal to step M51's in `round_same`), and `m80 evidence` compares the arrivals on the trail with step M51's own count for each request.

The requests, the policies, the replies, the other measures and the rule haven't changed. Before the whole run, `near2` ran once in each way, to find errors in the scripts. After it, `small`, `small2`, `coupled` and `wider`
ran with 6, 8 and 10 facts, only to look for a small example of a lost answer (`P:28647`). Those runs are in no table.
