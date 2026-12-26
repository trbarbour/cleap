# Protocol of step M50: large numbers checked on a term

Brief: `doc/TASK-LEAN-AFTER-654.md`, M50. Tree: `790d90cb`. Written and committed before the comparison was run. Before that I had tried `chain` at 100 and 3,000, once with each way, while a build was running.

## The question

Step M40 checks a point on the original term, and the kernel took seconds where a number was above 30,000. Where does that time go, and can another check make the same claim about the same term without it? No search has a part in this: the numbers are given.

## Ways to check

`Point.lean` says what each does: `today` (step M40's theorem), `term` (step M26's check alone), `rows` (a theorem that step M26 has already, for terms in its grammar), `numbers` (this step's check, in binary), and `count` (only `(Val.ofNat u).num? = some u`, for the largest number).

## Terms and numbers

The shape of a term is fixed, and `m` varies.

| Shape | Guards | The point |
| --- | --- | --- |
| `chain` | `m ≤ a`, `a ≤ b`, `2b ≤ c`, `c ≤ 2m` | `a = b = m`, `c = 2m` |
| `one` | `m ≤ a`, `a ≤ m` | `a = m` |
| `uses` | the first of `one`, and `a ≤ m` twenty times | `a = m` |
| `ten` | ten unknowns, each at least a twentieth of `m` below the one before | different numbers, `m` at most |
| `coefficient` | `m · a ≤ 3m`, `3m ≤ m · a` | `a = 3`, so only the coefficients are large |

- **Sizes for `chain` and for `count`:** 0, 1, 10, 100, 1,000; 4,096, 8,192, 16,384, 32,768 and 65,536 with the numbers beside them; 29,999, 30,000, 30,001; 131,072. The largest number of `chain` is twice that.
- **The other shapes:** 0, 100, 1,000, 8,192, 30,000, without `term`.
- **Beyond:** 10^6, 2^32, 2^64, 10^30 and 2^1000, for `rows` and `numbers`; and 10^6 once for `today`, to see how it fails.
- **Refusals,** on `chain` at 100, 1,000 and 30,000, and at 10^30 for `rows` and `numbers`: each number one too small (guard 1 fails); the numbers in the wrong order (guard 2); a last guard with one less, which fails only at the largest number (guard 4). The kernel must accept that this guard is named.
- **Step M40's own points:** the 3,892 that `scripts/m40/run.sh` finds without Z3, by `today` and by `numbers`, in one process, each once.

## Measures

1. The time to build the theorem, and the time of the kernel. Three times up to 5,000, and the median; above that once.
2. The size of the statement with its proof: objects with sharing, and nodes without.
3. The kernel's counts of unfolded definitions, from one more run.
4. The largest resident size of the process, and beside it that of a process with only the imports.
5. Axioms: another than `propext` and `Quot.sound` is an error.

**Limits:** 60 s and 8 GB of address space for a process, one job, `maxHeartbeats` 0, the package's match setting. A new process for each line. What passes a limit is counted and shown.

## Rule for the advice

Recommend `numbers` for points if all of these hold:

1. Each way says the same wherever two of them end.
2. Up to 1,000 the kernel takes at most 10 ms longer for it than for `today`, on every shape.
3. At 10^30 it takes at most twice as long as at 1, on `chain`.
4. On step M40's points it is no slower at the median.

If `rows` does as well on all of these, say so, since it needs no new check, and name what it can't do.

## Changes after this was fixed

- `wider.tsv` was added after `sizes.tsv`: `today` passed the 8 GB on `chain` from 29,999 on, where the largest number is 59,998. So `one` ran around 30,000 and up to 52,000 by `today`, with 13 GB of address space. A first try with `chain` in 13 GB was stopped, because it passed 60 s at 29,999.
- The stack of Lean's threads was tried by hand at a few sizes (`--tstack`).
