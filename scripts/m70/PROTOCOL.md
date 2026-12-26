# Step M70: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-726.md`, M70. Tree: cf83846a with `Cleap/Bridge/M70Before.lean` and `M70Probe.lean`. When this was written nothing had run on any request below.

**The question:** does a short search for a contradiction in the original rows save work, with every search that fails counted? What does it find that step M30's finder doesn't?

## The ways

Each way has 1,000 simplex steps in all. The finder is step M46's: 8 rounds, 60 facts, 1,000 divisors. It is step M30's, but can't run out of memory on the large numbers that eliminations make.

| Way | What |
| --- | --- |
| `finder` | the finder on the original rows |
| `chain` | step M53's chain takes out all unknowns but the first, in the written order, with at most 100 rows. Then the finder gets the last rows |
| `plain` | the search alone, `probe false`, with 1,000 steps |
| `P` for 2, 5, 10, 100 | the search alone with the division, `probe true`, with that many steps |
| `P+chain` | the same search. Where it has no answer, `chain` with the steps that are left |
| `P+finder` | the same search. Where it has no answer, `finder` with the steps that are left |

## The requests

Each asks whether some numbers satisfy the guards, with no value requested.

| Set | What | Size |
| --- | --- | ---: |
| `known` | the systems of step M25, with step M44's 45 requests without a bound among them | 58 at most |
| `fresh`, `wide` | step M44's two sets, with coefficients up to 3 and up to 9 | 2,000 each |
| `m45` | the systems of step M45 | 4,345 |
| `thousands` | step M46's set with coefficients up to 5,000 | 1,000 |

## The measures

1. The reply of each way: excluded, point or stopped. A derivation or a point about the original rows is checked again without Lean. No two ways may contradict each other.
2. For `plain`: each answer must be the finder's, with the same evidence (`probe_first`).
3. Exclusions of `chain` that the finder doesn't have, and the other way round.
4. Time of the compiled code, median of three runs for each request, the second in the reverse order. **The net saving** of `P+chain` is the time of `chain` less its own, over all requests of a set, so the searches that fail are counted. The time of those is given apart.
5. The end of each chain: complete, a condition on remainders, or too many rows.

**The rule:** a search in front is recommended for a way only if it saves time in all five sets for some P, and loses no answer.
