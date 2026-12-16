# Review: multiplicity, order and capsules (D23, D24, D25, D33)

16 December 2026 · Written by Claude for Timothy Barbour, with design advice from Fable · Required by `doc/ADOPTION.md` C1 ("settle D23–D25 together") before capsules, any ordered collection API, parallel merge, or an optimisation that changes multiplicity · **Decided:** Tim accepted all eight recommendations on 16 December 2026

## Why now

D24 says a capsule returns "a collection (a bag, in tree order) only if its inner search was exhaustive". D25 says parallel search "merges in tree order". D33 says ordinary queries observe membership only. Three facts found since make the current wording unsafe to build on:

1. **Breadth-first search does not produce tree order.** It produces level order (`KicsLean/Levels.lean`, step F1). Swapping two branches of `<|>` reverses the reported order with the same coverage (exhibit T13 of `doc/TASK-C1.md`). "Tree order" is not what the only proved search yields.
2. **Target decision paths are representation-dependent.** A free variable that is narrowed but irrelevant to the value yields two paths; a residual answer (R1's `positive`) yields one for infinitely many values. Counting paths would count representation, against L21.
3. **The source semantics has no counts.** S1's `Derives` is a relation in `Prop`; nothing defines how many derivations a source term has.

## Questions and recommendations

| # | Question | Alternatives | Recommendation |
| --- | --- | --- | --- |
| 1 | What a capsule returns | (a) a set; (b) an unordered bag; (c) a bag in tree order (D24 now) | **(b) as an abstract type whose eliminators are order-insensitive**: `isEmpty`, `member`, `count`, and a fold that requires a proof of commutativity. Order is then unobservable by typing, so D25's merge order cannot leak, and reordering optimisations are free. (a) loses Curry's counting set functions; (c) fixes an order the search does not produce. |
| 2 | What a count means | (a) target decision paths; (b) source derivations, once a source semantics counts them; (c) counts only for ground, variable-free inner computations, otherwise undecided; (d) no counts (sets at the boundary) | **(c) now, (b) later.** (a) counts representation (fact 2). (c) is honest and covers the ADOPTION test `zero` against `zero <|> zero` (counts 1 and 2). |
| 3 | Canonical order, if any | level order; source tree order; none | **None observable** (follows from 1). Tests may pin present order as "not promised" (D33). |
| 4 | Fuel and rounds | a capsule's value may change between rounds; or it is decided once | **Decided only at an exhaustive round** (no cut, no budget cut, nothing undecided), and then unchanged at every larger fuel, which `searchAt_stable` gives. Before that the capsule is undecided, never an incomplete collection (D24's reason). Replay invents no derivation. |
| 5 | Solver interplay | inner answers with stores counted; or not | **An inner undecided answer makes the capsule undecided.** Answers with theory stores may overlap (D23), so no count is defined for them. |
| 6 | Inner–outer links | negate; project; leave undecided | **As D24 says:** decided only with certified projection (step C1's projection where exact), otherwise the residual is kept and the capsule is undecided. |
| 7 | Parallel search | shared counter; deterministic budget split | **Deterministic split (D25)**, and a test parameterised by a completion-order permutation. With question 1, merge order is unobservable. |
| 8 | Optimisations inside capsules | any rewrite preserving membership; only rewrites preserving the bag | **Only rewrites preserving the bag** (counts), each with its effect precondition and a counterexample without it. Value-level deduplication is not one: it changes counts, and with stores it can lose coverage (exhibit T13). |

## What changes if accepted

- **D24:** "a bag, in tree order" becomes "an abstract bag with order-insensitive eliminators"; counts are defined for ground, variable-free inner computations and otherwise the capsule is undecided.
- **D25:** "merges in tree order" becomes "merges as a bag"; the budget split stays deterministic.
- **D33:** names the capsule's observations (membership, emptiness, count where defined) and the rewrites that preserve them.
- **D23:** unchanged for queries; a note that its once-only reporting is not elimination of equal values inside a capsule.

## Decision

Tim accepted the eight recommendations (16 December 2026). Two refinements, from `doc/REVIEW-39-53.md` §5 and design advice from Fable, sit inside that decision: a fold's law is right-commutativity (`f (f b x) y = f (f b y) x`), since commutativity of a binary operation alone does not make a sequential fold order-independent; and counts come in a second capsule slice, behind a static check that the inner computation has no free variables, with REVIEW-39-53's table of expected counts as the test oracle. If the target disagrees with a row of that table, counts are withheld and the question goes back to Tim.

The original request:


Accept the eight recommendations, or choose otherwise per question. Until then, step C1 builds only what observes membership (`Covers`), and no capsule, collection API, parallel merge or multiplicity-changing optimisation is started.
