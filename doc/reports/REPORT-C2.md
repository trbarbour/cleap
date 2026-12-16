# Report: step C2 (capsules)

16 December 2026 · brief: `doc/TASK-C2.md` · design: `doc/DESIGN.md` D24, D33, Q22; `doc/REVIEW-D23-25.md` (accepted by Tim); `doc/REVIEW-39-53.md` §5 · code: `KicsLean/Capsule.lean` (C2a), `KicsLean/CapsuleCount.lean` (C2b) · tests: `Cleap/Tests/Capsule.lean`, `Cleap/Tests/CapsuleCount.lean` · PR 58 (C2a) and the next one (C2b) · design advice from Fable for both parts (no escalation)

Both parts are done. The headline results:

> **Every row of the table agrees.** REVIEW-39-53 §5 proposed the counts 1, 2, 1, 2, 4 for `zero`, `zero <|> zero`, `let x := coin; zero`, `let x := coin; (x,x)` and `(coin,coin)`. The counted capsules give exactly these (`row_zero` … `row_two`), and the extra cases agree as well: a shared choice with equal arms counts 2, an outer choice selects one family per arm without multiplying. So counts are not withheld, and nothing goes back to Tim under Q22.

> **Counts are gated by typing.** A `CountedBag` can only come from `capsuleCounted P h`, where `h : VarFree P` proves that every run of the inner program is built without holes or guards. C2a's capsule has no `count` to call. `zero1` (`let x := free; (x =:= zero) &> x`) is refused (`zero1_not_varFree`), though its target search reports one answer.

> **The bag is stable across fuel, counts included** (`capsuleCounted_stable`). Once decided at fuel `k`, the capsule is the same counted bag at every larger fuel with the same budget, for the actual schedule `rounds`. This is the stability REVIEW-39-53 §5 asked for, proved, not tested.

> **The fold law agrees with D33.** `fold` takes right-commutativity, `f (f b x) y = f (f b y) x`. A commutative, associative operation satisfies it (`rightComm_of`), so D33's law is a special case and `reduce` is its corollary.

Every theorem depends on at most `propext` and `Quot.sound`, and the axioms are pinned.

## 1. Status

| Criterion | Status |
| --- | --- |
| Every check of `doc/CHECKS.md`; axioms pinned; audit re-pinned (584 declarations, 875 proofs) | Met |
| C2a: P1–P4, C1–C4 and their tests | Met (PR 58) |
| C2b: G1–G4, C5–C7, the five rows and the extra cases | Met |
| TRACE §25; this report | Met |

| Id | Theorem | Axioms |
| --- | --- | --- |
| C1 | `capsule_mem_iff` | pQ |
| C2 | `capsule_isEmpty_iff` | pQ |
| C3 | `capsule_decided_agree` | pQ |
| C4 | `capsule_undecided_of_not_exhaustive`, `capsule_undecided_of_rounds` | pQ |
| C5 | `CountedBag.count_pos_iff`, `CountedBag.size_eq_zero_iff` | propext |
| C5 | `forget_capsuleCounted` | none |
| C6 | `capsuleCounted_stable`, `capsule_stable`, `Refining.search_stable` | pQ |
| C7 | `perm_foldl`, `rightComm_of` | none |

## 2. Findings

### 2.1 What the target counts, for a program without variables

A counted capsule has one entry per answer of the exhaustive inner search. The search reports each decision path once (D23). Without variables, a decision path is a selection of an arm for each choice that the value demands, and a choice demanded twice is decided once. That is REVIEW-39-53's proposal ("distinct demanded source choice events and their selected arms, shared demands counted once per choice"), and the table confirms it on the target. An undemanded choice (`let x := coin; zero`) is never decided and adds nothing.

This is agreement on the fragment without variables, checked by tests. A source trace semantics that defines counts in general (D33, Q22) is still to come; it must agree with these rows.

### 2.2 Stability across fuel is exact for the actual schedule

`rounds k` and `rounds k'` (`k ≤ k'`) share their powers of two. Either `rounds k` is a prefix of `rounds k'`, or they differ in one round: `rounds k` ends with `k`, and `rounds k'` has a round `m ≥ k` in its place (`rounds_extend`). A run that is exhaustive stops there, so later rounds change nothing (`searchRounds_append`). Round `k` has no narrowing cut, so round `m` gives the same result (`Refining.searchAt_stable`), and the accumulated answers and flags are equal (`searchRounds_last`). Only the per-round statistics differ, and the capsule doesn't read them.

Not claimed: stability across budgets. A larger budget can turn an undecided capsule into a decided one; whether two decided capsules at different budgets have the same bag is tested only (C2a's `repeated_round`).

### 2.3 The gate is a proof per program

`VarFree` is a proposition, discharged by case analysis on the fuel for each test program. The generator does not emit it yet. A generator that proves `VarFree` for lifted definitions without `free`, or a checked syntactic certificate, would remove the manual step (follow-up). `VarFree` also does not yet imply that an exhaustive run is decided: proving that every answer of a hole-free program reads as ground needs a lemma about normal forms under probes, not done here. The tests show it on every row.

### 2.4 Compromises in the tests

- **Pairs are built by hand** over the runtime's `Pair.L N.L N.L` (rows 4, 5 and the shared extra). Generated products are not connected to the runtime (D28), so the generated `Prod.L` has no search. These rows test the counted capsule and the search, not the lifter's sharing, which D27 and its tests cover. The pair reader `GroundRead (Pair.L α β)` is new and proved sound.
- **A body that takes no supply gets no `Refining` bundle** (`@[logic] def zeroC : N := N.zero` has `zeroC.L : Nat → N.L`). Row 1 assembles the bundle from `zeroC.L` by hand.
- A choice captured from outside the capsule is out of scope (outer links, Q8).

## 3. Next

C2 closes the capsule unit as far as `doc/TASK-C2.md` scopes it. The remaining C units (C3 atoms inside search, C4 parallel search, C5 more theories) are next in the adoption plan. C3 changes the core constraint type and needs Tim's decision first.
