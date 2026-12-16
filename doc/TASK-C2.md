# Task brief: step C2 (capsules)

16 December 2026 · Drafted by Claude for Timothy Barbour, from design advice by Fable · Follows `doc/REVIEW-D23-25.md` (accepted by Tim on 16 December), `doc/REVIEW-39-53.md` §5, `doc/DESIGN.md` D24, D33, D36, Q22, and step C1b (`doc/reports/REPORT-C1b.md`)

## Goal and scope

A capsule is an inner search observed as a collection (Curry's set functions, D24). C2 is done in two parts:

- **C2a (this brief):** closed inner queries, observed at the level of sets. The parts are an abstract bag, a capsule that is decided only at an exhaustive round whose answers are all ground, and the order-insensitive eliminators `isEmpty`, `member`, `any`, `all`.
- **C2b (later):** `count` and a fold, behind a static check that the inner computation has no free variables. The oracle is the five-row table of `doc/REVIEW-39-53.md` §5. If a row fails, counts are withheld and the question goes to Tim (Q22).

Out of scope: capsules inside logic code, outer links with certified projection (Q8), parallel search (D25), and optimisations inside capsules (D33).

## Decisions fixed for C2a

| # | Question | Decision |
| --- | --- | --- |
| P1 | Collection type | `Bag β := Quotient (List.Perm)`. Eliminators go through `Quotient.lift`, so none can observe order (D33). It has no `DecidableEq` and no `Repr`. |
| P2 | When decided | Only when the inner `Refining.search` reports exhaustive and every reported answer reads as a ground value (`GroundRead`). Otherwise the capsule is `undecided`, never an incomplete collection (D24). |
| P3 | Ground reading | `GroundRead.read a = some v → ∀ σ, Instance σ a v`. A residual answer such as `positive`'s `succ y` doesn't read, so the capsule is undecided (presence needs a witness, D36). |
| P4 | Multiplicity | The bag keeps the reported answers' multiplicity, but C2a exposes no eliminator that sees it. |
| P5 | Fold law | Resolved in C2b as agreement, not conflict: `fold` takes right-commutativity, `f (f b x) y = f (f b y) x`, the law for a left fold with a seed; DESIGN D33's commutativity and associativity for a binary reduction implies it (`rightComm_of`), and `reduce` is the corollary. |

## Theorems (C2a)

| Id | Statement |
| --- | --- |
| C1 | `capsule_mem_iff`: membership in a decided capsule is exactly the program's denotation |
| C2 | `capsule_isEmpty_iff`: a decided capsule is empty iff the program has no answer |
| C3 | `capsule_decided_agree`: two decided capsules of one program are equal, whatever their fuel and budget |
| C4 | `capsule_undecided_of_not_exhaustive`, `capsule_undecided_of_rounds` |

## Tests (C2a)

`zero` and `zero <|> zero`; swapped arms give the same capsule; a repeated round; an unfinished inner search is undecided at every fuel; a budget cut; a residual answer is undecided though exhaustive; an outer choice at the query level gives one capsule per arm.

## C2b: counts and folds (done)

Design advice from Fable (no escalation): a static gate rather than a run-time check; a counted bag that only the gated constructor can produce; right-commutativity as the fold law; real pairs for the table's pair rows; stability of the bag, counts included, across fuel.

| # | Decision |
| --- | --- |
| G1 | `VarFree P := ∀ n, HoleFree.holeFree (P.run n Supply.root)`: every run is built without holes and guards. `HoleFree` has instances for the runtime's `N.L` and `Pair.L`; tests give one for the generated Peano type. A map-based check would be unsound: choice and hole IDs share one namespace. |
| G2 | `CountedBag β` wraps a `Bag β` with a private constructor. The only producer is `capsuleCounted P (h : VarFree P) k budget`. `size`, `count`, `fold`, `reduce` exist only on `CountedBag`, so C2a's `capsule` has no count to call. |
| G3 | A count is the number of answers of the exhaustive inner search with that value. The search reports each decision path once (D23); without variables a path is a selection of arms of the demanded choices. |
| G4 | Stability across fuel is required for the bag, counts included, at a fixed budget, for the actual schedule `rounds`. |

| Id | Statement |
| --- | --- |
| C5 | `CountedBag.count_pos_iff`, `CountedBag.size_eq_zero_iff`, `forget_capsuleCounted`: counts cohere with membership and emptiness, and forgetting them gives C2a's capsule |
| C6 | `capsuleCounted_stable`, `capsule_stable`: a decided capsule is the same bag at every larger fuel |
| C7 | `perm_foldl`, `rightComm_of`: the fold law and D33's special case |

Tests (`Cleap/Tests/CapsuleCount.lean`): the five rows of REVIEW-39-53 §5 (1, 2, 1, 2, 4), a shared choice with equal arms (2), replay at larger fuel, an outer choice (one family per arm, not multiplied), counts, size, `reduce` and a right-commutative fold on one capsule, and the gate refusing `zero1`, which has a variable.
