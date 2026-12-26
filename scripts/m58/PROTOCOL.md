# Step M58: what is measured, fixed before an unseen request was drawn

Brief: `doc/TASK-LEAN-AFTER-692.md`, M58. Tree: main da85c381, which has steps M46 and M51, with `Cleap/Bridge/M58Triple.lean`.

**The question:** what do sums of three unknowns add to step M51's finder, if they share its budgets?

## How the selection was made

On the sixteen files of step M51 and on the training sets of `cases.py` (seeds 5800 to 5809) I tried 4, 8, 16 and 32 triples a round, budgets from 100 to 1,000 sums, and two sources for the triples. The active facts
alone suggested the wrong triples for `threeway`: 91 exclusions with 16 triples, against 152 with all of them. With the sums of two guards as a second source it was 149. More than 16 a round added little.
These sets are the training, and no figure from them is evidence for the rule.

## The ways

All have dominance, 60 active facts, an archive of 1,000 lines, 8 rounds, and 2,000 simplex steps for each request, step M30's part included.

| Way | Asked in each round, pairs first | Sums for the whole request |
| --- | --- | ---: |
| `m51` | step M51's finder: pairs | no limit |
| `pairs` | pairs | 300, 100 |
| `all-4` | pairs, and all signed triples where there are at most 4 unknowns | 300, 100 |
| `all-9` | pairs, and all signed triples | 300, 100 |
| `picked-8`, `picked-16` | pairs, and the 8 or 16 triples that most active facts and sums of two guards suggest | 300, 100 |

The proposal is `picked-16` with 300.

## The unseen requests

| Set | What | Requests |
| --- | --- | ---: |
| `coupled` | 3 or 4 unknowns, one equation, 3 or 4 other guards, coefficients up to 5, constants up to 10 | 20,000 |
| `coupled5` | 4 or 5 unknowns, one equation, 4 or 5 other guards, constants up to 20 | 10,000 |
| `wider` | 3 to 5 unknowns, 4 to 7 guards, coefficients up to 9, constants up to 40 | 10,000 |
| `crowded` | 5 to 7 unknowns, 6 to 9 guards, coefficients up to 9, constants up to 40 | 1,000 |
| `threeway` | made for triples: a signed sum of three unknowns can only be half of an odd number, and each side of that is split between two guards. After each such system the same one with one guard looser by 1 | 2,000 |

The seeds are 5850 to 5859. `threeway` is made so that triples should help. It shows what they can do, and not how often it happens.

## The measures

1. Replies, and for a stop its reason. Every derivation and point is checked again without Lean. No two ways may contradict each other. `m51` and `pairs` with 300 are compared, too.
2. Exclusions and solutions lost and gained by name, against `pairs` with the same budget.
3. Lines of the derivations where both exclude, sums asked, simplex steps, active facts, archive.
4. Compiled time: three runs of each way, the second in the reverse order, the median for each request.

**The rule:** `picked-16` with 300 sums is recommended over pairs if it loses no exclusion against `pairs` with 300, gains more solutions than it loses, and takes at most 10% more time over all sets but `threeway`.
