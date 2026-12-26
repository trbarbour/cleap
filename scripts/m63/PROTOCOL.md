# Step M63: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-692.md`, M63. Tree: main da85c381 with `Cleap/Bridge/M63Joined.lean`. When this was written, the program had been built and run on no request.

**The question:** in one search with a limit each for divisors, active facts and lines of evidence, does an early stop pay, and which answers depend on the policy for facts?

## The ways

All have 8 rounds, 2,000 simplex steps in both parts together, and 1,000 lines of archive. **These limits are the same for all ways**, so no policy has more work to spend.

| What | Values |
| --- | --- |
| Policy | `append`: no fact ever leaves (step M41's). `dominance`: a new fact pushes out those that it implies. `both`: with eviction too, for reference |
| Active facts | 60, the default, and 30, where lists are often full |
| Divisors, for both parts together | 100 and 1,000 |
| Early stop | `never`. `sound`: only where nothing can change. `copied`: step M46's test on dominance too, **the broken control** |
| Reference | step M51's finder, which has no limit for divisors (`any`) |

## The requests

| Set | What | Size |
| --- | --- | ---: |
| `open` | those of step M51's 161,261 that its second part runs on, with 60 facts. The four points that dominance lost are among them | about 14,900 |
| `m33`, `m45`, `parts` | step M46's controls, with small coefficients. Most end in the first part | 23,956 |
| `scaled` | step M46's, where an allowance of 100 lost an answer | 300 |
| `thousands` | step M46's, coefficients up to 5,000 | 1,000 |
| `tens` | new: 2 to 4 unknowns, 3 to 5 guards, coefficients up to 60 and constants up to 300 (seed 6300) | 2,000 |

## The measures

1. Replies. Each derivation and each point is checked again without Lean. No two ways may contradict each other.
2. Lost and gained answers: `sound` and `copied` against `never`, each allowance against `any`, dominance against `append`.
3. What the theorems say, on every request: where nothing was left out, the run is step M51's, with its evidence and work. Where `never` had enough, `sound` has the same answers and simplex steps. No limit is passed.
4. Status: how often a stop is whole (closed, or full), exhausted or skipped.
5. The work: divisors and simplex steps, and the time of the compiled search. The median of three runs for each request, the second in the reverse order. `thousands` without a limit runs once.
6. The four reported points (`T:52`, `T:231`, `T:603`, `T:923`) with 0 to 1,000 divisors and 250 to 4,000 simplex steps, for both policies.

## The rules

- **The early stop pays** if `sound` saves 5% or more of the time on a set at the recommended allowance, and loses no answer against `never` in total over the sets.
- **The recommended allowance** is 100 if it loses no answer against 1,000 on any set with the recommended policy, and otherwise 1,000.
- **The recommended policy** is dominance if it has at least as many exclusions as `append` on each set, at 60 facts.

## Changes after this was fixed

A trial run of five ways showed that `sound` can lose answers after all: with 100 divisors for both parts it had 337 points on `thousands`, and `never` 362. What the first part saves goes
to the second, whose cuts then take the places of better facts. So **the finder got a second way to share the allowance, one for each part** (`50+50` and `500+500`), where the theorem holds for
every allowance, and these ways were added for dominance. The sets, the other ways, the limits, the measures and the rules haven't changed.

**The first full run was stopped and its times thrown away.** `1000` and `500+500` did the same work on `open`, simplex step for simplex step, and took 28.7 and 16.6 s. The compiled finder ran its first part again
for each of its numbers that the second part asked for. Now the first part is handed over as a value (`later`). No reply changed. **Step M51's finder has the same fault**: its second part calls
the first one again for the steps that are left. So the times of `any` contain the first part twice, and they aren't compared with the others.
