# Step M98: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-867.md`, M98. Tree: a5558f9c with `Cleap/Bridge/M98Source.lean`. When this was written the finders had run on `boxes` of `M98Client` and `oddSame` only.

**The questions:** what does the kernel pay for a derivation that was carried back through eliminations, next to the one that the finder makes from the original rows? What would it pay to find them itself?
And are there requests where the finder stops on the original rows, and answers after an elimination?

## The requests

| Set | What | Size |
| --- | --- | ---: |
| `known`, `fresh`, `wide`, `m45`, `thousands` | step M70's five sets, unchanged, as in step M88 | 45, 2,000, 2,000, 4,345, 1,000 |
| `boxes` | `q·(a_1 + … + a_m) + k ≤ q·t` and `q·t ≤ q·(a_1 + … + a_m) + q - 1` for q in 2, 5, 10, 20, 50, 100, 200, 500, 1,000, 2,000, 5,000, 10,000, m from 1 to 3, and k = 0 and 1. Made to be bad for the finder, after what was seen on `boxes` | 72 |

Every request is a term, step M21's `query`. The chain takes out all unknowns but the first in the written order, with at most 100 rows, and step M46's finder with its default limits gets the last rows. **A case** is
a request that is excluded there after at least one link. The rest is counted by reason, for both ways: the finder on the original rows (direct) and after the chain (carried).

## The measures

For each case the kernel gets these statements about the term, each proved by `Eq.refl`. The time is that of adding the theorem, median of three runs, with the order turned round in the second:

1. `direct`: the check of the finder's derivation from the original rows, where it has one.
2. `carried`: the check of the translated derivation, with shared rows.
3. `carrying`: the check, with the chain and the translation made by the kernel, from the derivation about the last rows.
4. `searching`: the finder itself run by the kernel on the original rows. Only for the first 100 cases of each set. A case where the kernel doesn't finish it is counted.

**In words:** "about the same" is a sum of times within 25% over a set. Losses and gains are counted per case. Nothing here decides an adoption.

## Added after the first trial

The program was tried on `known` and on the first 30 requests of `boxes`. Each check took 10 to 20 ms however short its derivation is. So there is a fifth statement, `building`: the rows are built from the term and
looked at, without a derivation. Nothing else was changed.

In the first run the kernel took 9 seconds for the finder on `boxes` with q = 100, 17 with q = 200, and didn't come back in minutes for a larger q. So `searching` is measured in that set for q up to 100, the first 18
cases. The runs of the other sets were kept.
