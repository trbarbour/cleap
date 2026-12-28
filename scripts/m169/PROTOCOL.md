# Step M169: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-1258.md`, M169. Tree: be9e3a71 with `Cleap/Bridge/M169Rescue.lean`. When this was written the theory was proved, and the program had been tried on the first 150 streams of `turns`, `edit` and
`recast` of step M160's nine sets. It had shown that the new ways miss far fewer contradictions than `kept`, and that each still missed 1 or 2 that `shared` knows. No times had been compared. The set `unseen` had not been run.

**The questions:** where do step M160's `kept` and `shared` part? Can evidence that would be lost be worked out again at that moment, and only then? How many answers are truly missed, apart from requests that have an answer and
no derivation? What does a derivation for each contradiction cost where nothing is kept at all?

## The streams

All of step M160's, byte for byte, and **the set `unseen`** (seed 169, 500 requests, 3 to 6 unknowns, 5 to 10 rows with coefficients up to 5) in all its kinds.

**What is true** is asked from outside: `truth.py` finds a solution for the rows of each moment, which is checked, or Z3 says that there is none. The second is not proved in Lean. It is only used to count what is missed.
A way that says "no solution" where there is one ends the run.

## The ways

Step M160's nine, unchanged, and three more:

| Way | What it does |
| --- | --- |
| **`early`** | `kept`. When a row gets weaker and nothing stays, step M53 runs on the few old rows that were named, and on the same rows as they stood just before the edit. Each derivation is tried with the new row. Only if neither is accepted there is a run on all rows |
| **`spare`** | the same, but only after a run on all rows has shown nothing |
| **`once`** | nothing is kept. A run at each moment, as `fresh`, and step M160's derivation, also beside a condition on remainders |

Everything else is as in step M160: who asks, the replay by step M23's check inside the time, the median of five with the ways in turn, the small objects, the memory at the start and after 8 and 16 edits. A derivation that the check
refuses ends the run.

## The rules

**R0 to R7, N1 to N3 and K1 to K7 of `scripts/m160/PROTOCOL.md` in the same words**, on the ten sets (30 ratios), for all ways there and for `early` and `spare` where `kept` stands. What failed there is reported again, and I expect it to fail again.

New ones:

- **Q1:** `early` and `spare` know no less than `shared` and no less than `kept`, at any moment. *I expect this to fail in a few moments of `recast`: two streams of evidence can part, and nothing proves the opposite.*
- **Q2, missed answers:** at each rate each of them misses at most half of the contradictions that `kept` misses, by `truth.py`, on everything together. The same in the set `unseen` alone.
- **Q3, time:** at most 1.02 of `kept` at each rate, for `turns`, `seeds` and `edit`, and for `recast` by itself.
- **Q4, memory:** after 8 and 16 edits at most 1.10 of `kept`.
- **Q5, tails:** R5 for `recast` too.
- **Q6, no memory:** `once` has a derivation for each contradiction that `fresh` shows, and takes at most 1.02 of `fresh` at each rate.
- **Q7, early or spare:** the one that takes less time on everything together at more of the three rates. If they are within 0.005 at all of them, `early`, which knows more in the trial.

**The chosen one is recommended in place of `kept` for experiments that need a derivation each time** if K1, Q2, Q3 and Q4 hold for it and it misses none of R4 to R7 that `kept` meets. No command keeps anything through edits, and whether one should isn't
decided here.

## A second question, written after the first run and before anything was run for it

The first run counted, by `truth.py`, 459,484 moments without a solution, and no way knows more than 264,586 of them. The rest is no matter of edits. Since step M125 the search takes out **all unknowns but the first**, and what is left
about that one can be `x ≥ 8` and `x ≤ 0`, which step M53 doesn't put together. So Q2 couldn't be met by any fallback. Here **the first unknown is taken out too, as the last one** (`all`). The search, the proofs and the ways are the same.

`fresh`, `shared`, `kept` and `spare` in both orders, in one run with the ways in turn, twice; and what happens at each moment with `all`. The rules are for `kept` with `all` against `kept` as before:

- **S1:** it misses at most half as many contradictions, at each rate. This is Q2 again.
- **S2:** it takes at most 1.02 of the time at each rate, for `turns`, `seeds`, `edit` and `recast` in each set (40 ratios).
- **S3:** the 95th percentile against `kept` is at most 1.10 for the same four kinds, where `kept` takes 0.1 ms or more.
- **S4:** each request about a known contradiction has a derivation, with at most 64 bits.
- Reported only: what `spare` still adds with `all`, how the ways part.

**The same day, after both runs of both questions:** `why.py` asks where a new run stops at the moments that it misses, for the kind `edit`. There was no rule for it, and it only explains. `repeat.py` is rule R0.
