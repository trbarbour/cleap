# Task brief: step R2 (sort-safe products)

16 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/ADOPTION.md` R2, `doc/REVIEW-24-36.md` §2, `doc/ARCHITECTURE.md` §4 and the recommendations of `doc/reports/REPORT-R1.md` §5

## Goal and scope

Up to step R1 every proved instance theorem is about single-sort maps. Step R1 pinned a well-scoped map that aliases a number hole to a pair hole and has no model (X1–X3). This step closes that gap for one closed product signature (L14, D28) and then proves the joint-answer examples of L17. In order:

0. **Sorts and compatibility.** A sort signature, a proof-level sort context, and a compatibility predicate between context and map. X1–X3 change status: the counterexample map is *not compatible*. Positive controls are compatible.
1. **Preservation.** Every operation that extends a map preserves compatibility: constructor binding, aliasing, merging two decided terms, guard insertion and branch selection. A contradiction in the second field of a merge fails after the first field succeeded.
2. **One joint model.** For every compatible well-scoped map, one coherent valuation that satisfies the map and gives every sorted ID a ground term of its sort, built once per canonical class from the sort's witness. A comparison of the two representations of Q17 for this signature.
3. **The instance theorem over compatible states.** For typed terms, every reported answer has an instance, and every map a round reports is compatible (search induction). Includes a pair-typed variable and a nested product with repeated fields.
4. **Joint answers.** `(x, y)` with `x =:= succ y` covers `(a, b)` iff `a = succ b`; `(x, z)` with fresh `z` covers `(a, b)` iff `a` is positive; `(1, 7)` separates them; `x =:= y` returning `(x, y)` covers the diagonal.

Out of order is out of scope. **If time runs out, stop in the order above** and report. A negative result, reported with its smallest failing case, is a success.

A sibling thread runs step S2 in parallel. It owns new files under `Cleap/Bridge/`, TRACE section 16 and `doc/reports/REPORT-S2.md`. This step takes TRACE section 17 and `doc/reports/REPORT-R2.md`, adds new modules under `KicsLean/`, makes no edits to `Cleap/Source/`, and appends at most one row to `doc/CHECKS.md`.

## Inputs

- **Design:** `doc/DESIGN.md`: L14, L17, L21; D10, D28, D30; Q15, Q17. Sections Meaning ("An answer denotes a relation") and Lifted types.
- **Reviews:** `doc/REVIEW-24-36.md` §2 ("What I would change"); `doc/ARCHITECTURE.md` §4.
- **Earlier work:** `KicsLean/SortCounterexample.lean` (X1–X3); `KicsLean/Unification.lean` (`build`, `model`, `model_spec`, `addBind`, `addAliasF`); `KicsLean/Completeness.lean` (`Completes`, `bfs_answers_inv`, `searchAt_has_instance`); `KicsLean/OpenAnswer.lean` (`Covers`, `Refining.covers_iff`); `doc/reports/REPORT-R1.md` §5.
- **Lean:** 4.25.0, core only. `lake build --wfail`, `lake test`, `scripts/check-forbidden.sh`, `scripts/check-classical.sh`, `scripts/check-compat.sh` and `scripts/test-checks.sh` must keep passing.

## Rules

- `decide +kernel` is allowed for closed computations; `native_decide`, `sorry` and new axioms are not.
- Theorems use at most `propext` and `Quot.sound` (L13's target, met since step A1). Pin each headline theorem's axioms with `#guard_msgs` on `#print axioms`.
- No direct classical principle. Add every new module to `scripts/check-classical.sh` by hand.
- Add new modules. Change existing modules only by an import line in `KicsLean.lean`. `Completes` stays as it is: the generator connects types to it (`Cleap/Meta/Connect.lean`).

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Y1 | The signature | Closed: `Srt := nat \| bool \| prod a b`. Constructor `k` of a sort has a list of field sorts (`Srt.ctors`), matching the constructor numbering of `N.L`, `Bool.L` and `Pair.L`. Field sorts are **position-determined**: `Srt.field s t`, with a law tying it to `ctors`. Sums, whose field sorts depend on the constructor, are out of scope; record what they would need. |
| Y2 | The context (D28) | A proof-level `SortCtx : Path → Option Site` with `Site := data s \| branch` for root IDs. The sort of an argument hole `arg t i` is derived structurally: `field (sortOf i) t`. It does not depend on the map, so preservation proofs need no reasoning about map changes. The runtime map and `GTerm` stay untyped. |
| Y3 | Compatibility | `Compatible Γ D`: every `ctor k a` entry at a data ID of sort `s` names a constructor of `s` with arity `a`; at a branch site it has arity 0; at an ID with no site there is no entry. Every alias joins two data IDs of one sort. Decidable, with a checker proved sound. |
| Y4 | Typed terms and bindings | A binding is typed when it would be a compatible entry. A term is typed when every hole has its type's sort, every `choice` either narrows a data ID with exactly its sort's arities or selects a branch at a branch site with arities 0, and every guard's bindings are typed. A class `SortedTerm` per lifted type, with instances for `N.L`, `Bool.L` and `Pair.L α β`. |
| Y5 | The model | `smodel Γ D`: as `DecisionMap.model`, except that an undecided canonical class gets the **witness of its sort** instead of `app 0 []`. One completion per canonical class, shared by every occurrence. |
| Y6 | The instance theorem | Stated over compatible states, next to `Completes`, which is unchanged. The search carries compatibility as an invariant of `bfs_answers_inv`, which gives "every reported map is compatible" for typed programs. |
| Y7 | Product queries | Reference-level programs over `KicsLean.Pair.L N.L N.L`, written by hand as in `ReferenceMilestone.lean`. `Prod` is not connected to the generator (REPORT-R1 §5.1), and the bridge to source belongs to S2. |
| Y8 | Coverage | Through `Refining.covers_iff` (K4), which needs a `Completes` instance. Give one for products whose pair level has no holes (tuples of connected types); its instance proof may use the untyped model only where every hole is of a base sort, and the report must say so. Pair-typed variables are covered by Y6. |

## Work and theorems

All without `sorry`. Ids are for the report and TRACE.

### R2.0 Sorts and compatibility (`KicsLean/Sorts.lean`)

| Id | Statement | Requirement |
| --- | --- | --- |
| Z1 | `Srt`, `ctors`, `field`, `field_ctors` (the law of Y1), `hasSort`, `witness`, `hasSort_witness` | Required |
| Z2 | `SortCtx`, `sortOf`, `Compatible`, `compatibleB` with `compatibleB_sound` | Required |
| Z3 | X1–X3 change status: under `Γ = [i ↦ N, j ↦ N × N]`, the map `D = [(i, alias j)]` of `SortCounterexample` is well-scoped and **not** compatible | Required |
| Z4 | Controls: a same-sort alias, two independent pair holes, a pair sharing one component with a number, all compatible | Required |

### R2.1 Preservation (`KicsLean/Sorts.lean`)

| Id | Statement | Requirement |
| --- | --- | --- |
| Z5 | `sortOf_canon`: on a compatible map, canonicalising keeps the sort | Required |
| Z6 | `addBind`, `addAliasF` (merging included), `addBinds` with typed bindings preserve compatibility | Required |
| Z7 | `branchMaps` of a typed choice preserve compatibility; so do the children of a search node of a typed term | Required |
| Z8 | A merge whose second fields contradict fails after its first fields succeeded (two decided pairs `(x₀, 0)` and `(x₁, 1)`); checked by `decide +kernel` | Required |

### R2.2 The joint model (`KicsLean/SortedModel.lean`)

| Id | Statement | Requirement |
| --- | --- | --- |
| Z9 | `smodel_spec`: for a compatible well-scoped map, `smodel Γ D` is coherent, satisfies `D`, and every ID with sort `s` gets a term of sort `s` | Required |
| Z10 | Q17: the indexed representation `IVal s` and the raw image `{g // hasSort s g}`, with decoding, encoding and round trips on the image; compared in the report on proof size, decoding, sharing and run time | Required (small) |

### R2.3 The instance theorem over compatible states (`KicsLean/SortedSearch.lean`)

| Id | Statement | Requirement |
| --- | --- | --- |
| Z11 | `SortedTerm` with instances for `N.L`, `Bool.L`, `Pair.L α β` | Required |
| Z12 | `sorted_has_instance`: a typed term whose probe under a compatible well-scoped map is a value has an instance under `smodel` | Required |
| Z13 | `searchAt_compatible`: every map a round of a typed program reports is compatible; `searchAt_has_instance_sorted` | Required |
| Z14 | A pair-typed variable `p` and a nested product with a repeated field, such as `p =:= (x, x)` returning `(p, x)`: the run's answers have instances by Z13; the counterexample shape `(hole i, hole j)` is typed but its map is rejected by Z3 | Required |

### R2.4 Joint answers (`KicsLean/Products.lean`, `KicsLean/ProductQueries.lean`)

| Id | Statement | Requirement |
| --- | --- | --- |
| Z15 | `Completes`, `Agrees`, `LawfulProbe` for tuple products (Y8) | Required |
| Z16 | `pairSucc := (x =:= succ y) &> (x, y)`: every exhaustive run covers `(a, b)` iff `a = succ b`; a concrete run, by `decide +kernel` | Required |
| Z17 | `pairFresh := (x =:= succ y) &> (x, z)`: covers iff `a` is positive; `(1, 7)` covered here and not by Z16 | Required |
| Z18 | `pairDiag := (x =:= y) &> (x, y)`: covers iff `a = b` | Required |

## Acceptance criteria

- [ ] All checks pass.
- [ ] Z1–Z18 are proved, or the report names where and why it stopped, with the smallest failing case.
- [ ] Axioms pinned: at most `propext` and `Quot.sound`.
- [ ] New modules are listed in `scripts/check-classical.sh`.
- [ ] `doc/TRACE.md` gains section 17, one row per theorem group, naming L14, L17, L21, D28, D30, Q17.
- [ ] `doc/reports/REPORT-R2.md` is written.

## Out of scope

- Sums and constructor-dependent field sorts; a subsort hierarchy (ADOPTION R2: wait for a concrete need).
- Connecting `Prod` to the generator, and the transport of D30.
- Changing `Completes` or any existing theorem.

## What to report back

`doc/reports/REPORT-R2.md`: status per criterion and theorem with pinned axioms; design findings (what in D28, D30, Q17 or this brief proved wrong or underspecified); choices made; proof cost; recommendations for C1 and E1.
