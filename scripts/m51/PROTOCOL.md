# Step M51: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-654.md`, M51. Tree: 790d90cb with `Cleap/Bridge/M51Retire.lean`. No request had been given to the new finder when this was written. The policy of eviction was chosen by the argument in the
module, not by trying several.

**The question:** what do dominance and eviction gain and lose, when the number of active facts has the same limit?

## The ways

All have 8 rounds, 2,000 simplex steps for each request, step M30's part included, and an archive of 1,000 lines.

| Way | What | Active facts |
| --- | --- | --- |
| `m41` | step M41's finder | 60 |
| `off` | this step's with both ways off, which must be the same | 30, 60, 100 |
| `dominance` | a new fact pushes out those that follow from it | 60, 100 |
| `evict` | at the limit the derived fact leaves that no bound has named for the longest time | 60, 100 |
| `both` | the two together | 30, 60, 100 |
| `short` | `both` with 60 facts and an archive of only 100 lines | 60 |

## The requests

| Set | What |
| --- | --- |
| step M41's fourteen files | step M34's sets, the neighbours of its eleven requests, and the new draws: 160,207 requests. Among them are **the ten that only a tree excluded at 60 facts** |
| `near2` | neighbours of the five of these ten that were new draws: each guard looser by 1 and by 3. Many of them have a solution |
| `crowded` | 1,000 systems with 5 to 7 unknowns, 6 to 9 guards, coefficients up to 9 and constants up to 40 (seed 60). Here the limit of facts should matter more often |

## The measures

1. Replies, and for a stop its reason. Every derivation and point is checked again without Lean. No two runs may contradict each other. Where step M30 answers, all runs give its evidence.
2. Requests lost and gained against `off` with the same limit, exclusions and solutions apart. The ten one by one.
3. The most active facts at one time, the lines of the archive, the lines of the derivation and the rows named in it. Facts that came, were pushed out, and were evicted.
4. Compiled time: three runs of each way (`m41` and `short` one), the second in the reverse order; the median for each request.
5. For every state at the end, the archive and each active fact by step M23's check. `rounds_good` proves this, so a failure would be an error of the measurement.

**The rule:** a way is recommended for a limit if it loses no exclusion against `off` with that limit. If it loses solutions, their number is reported beside it. Between two such ways the one with more
exclusions, then with less time.

## Changes after this was fixed

The finder, the policy, the ways, the requests, the measures and the rule haven't changed. Before the whole run I ran `crowded` once with four of the ways, to see how long it takes. Added afterwards: the mode
`retired` of `m51`, which counts derivations that use a retired fact, and in `summary.py` that step M30's part is compared only between ways with the same limit of facts. Its answers do depend on that limit.
