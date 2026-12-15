# Task brief: KiCS2-for-Lean prototype, step 2b (corrections from review)

13 December 2026 · Timothy Barbour

## Goal and scope

Correct the step 1–2 core in `KicsLean/` so that it matches the updated design. Two reviews and the prototype's own report found the following:

- a unification bug: the satisfiable query `x =:= 1; y =:= 1; x =:= y; x` reports no answers, flagged exhaustive;
- a completeness flag that can't express "both cut and undecided";
- an exhaustiveness theorem that is false as first stated;
- an adequacy theorem that is too weak.

This step fixes those, proves the corrected theorems, and adds the regression tests the reviews proposed. Nothing else changes.

Everything is still written by hand: no macros, no elaborators, no `MetaM`. Where the design and this brief disagree, follow this brief and record the disagreement in the report. Where neither decides something, choose, keep the choice small and reversible, and record it.

## Inputs

- **Design:** `doc/DESIGN.md`, updated on 13 December. Relevant: Meaning (approximation order, exhaustiveness theorem, adequacy), Lifted types (unification paragraphs), Search, and decisions D10, D12, D22, D23.
- **Previous brief and report:** `doc/TASK.md` (decisions B1–B15 still hold unless changed below) and `doc/reports/REPORT.md` (findings F1–F11).
- **Second review:** `doc/Astra-CLeaP-design-review.md`, §6 (exhaustiveness), §7 (unification) and §16 (regression suite).
- **Lean:** 4.25.0, Lean core only, as before. `lake build --wfail`, `lake test` and `scripts/check-forbidden.sh` must keep passing.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| C1 | How the search knows a variable's arity when merging | A constructor decision records its arity: `Decision := ctor (index arity : Nat) \| alias (j : ID)`. Whoever creates the decision (narrowing, `bindHole`) knows the type, so it knows the arity. This replaces the per-type arity table the design mentions; record whether that works out. |
| C2 | Aliasing two decided variables | Canonicalise both. If they are the same canonical ID, nothing to do. If both are decided, their constructor indices and arities must agree (otherwise fail), and their argument holes `k :: i` and `k :: j` are aliased pairwise, recursively, with the same procedure. If one is undecided, it becomes an alias of the other. Order of constraints must not matter (see tests U5–U8). |
| C3 | Occurs check | Before binding a variable `i` to a constructor term or aliasing it to `j`, check that canonical `i` does not occur in the other side, following aliases and constructor edges through the map. If it does, the branch fails. `resolve` keeps its fuel bound of map size plus one, but must never run out on a map built by `bindHole` and `addBind`; prove this if it is cheap, otherwise test it. |
| C4 | Completeness flags | `structure Flags where narrowingCut budgetCut undecided : Bool`. A round is exhaustive when all three are false. A `cut` node sets `narrowingCut`; an exhausted node budget sets `budgetCut`; `undecided` cannot occur yet (no theories) but must exist. Flags of several rounds are not combined: the result of `search` carries the flags of its last round. |
| C5 | Rounds | `search k` runs rounds at fuel 1, 2, 4, … below `k`, then `k`, and stops after the first exhaustive round. Implement the stop only after theorem E below is proved; it is what justifies it. The stop applies only to programs that come with a proof that they refine with fuel (for example a structure bundling `P` with that proof); other programs run all rounds. |
| C6 | Answers | Unchanged from B12: open answers are allowed; answers from distinct decision paths are reported separately. |
| C7 | Pairs for the tests | Add a lifted pair `Pair.L α β` (one constructor `mk`, plus the five extra constructors) with `NonDet`, normalisation and `=:=`, so that the pair tests below can be written. Arity 2. |

## Theorems

All without `sorry`; axioms at most `propext`, `Quot.sound`, `Classical.choice`, as before. Existing theorems must keep holding; adapt them to the changed definitions.

- **E, corrected exhaustiveness (required).** Let `P` refine with fuel: `P n s ⊑ P m s` whenever `n ≤ m`. (`Program` is only a function type, so this is a hypothesis, not automatic: without it, `P n _ := if n ≤ 1 then .fail else .zero` is exhaustive and empty at fuel 1 yet has an answer at fuel 2. Programs built from lifted functions satisfy it by their argument-monotone lemmas, as `guardedDouble_mono` shows; prove it for every test program used with the early stop.) If `searchAt n P` returns all three flags false, then for every `m ≥ n`, every `D` and every `v` with `eval D (P m s₀) = value v`, there is a reported answer `(a, Dₐ)` such that `Dₐ` is contained in `D` up to canonical IDs, and `v` is `a` with its open holes resolved through `D`. The earlier `theorem5_counterexample` must still hold: it shows why "instance" is needed.
- **A, adequacy on decision-map inputs (required) for `add` and `not`.** For every `D`, `x` and `v`: if `eval D x = value (embed v)`, then for every fuel `n`, `eval D (f.L n s x)` is either `value (embed (f v))` or `cut`, and there is an `N` such that it is `value (embed (f v))` for all `n ≥ N`. For `add`, both arguments.
- **U, unification specification (stretch).** State it against a plain reference substitution: the solutions after `a =:= b` are exactly the earlier solutions under which `a` and `b` denote the same finite term. Prove it if time allows. In any case, write the reference unifier and compare it with the real one by exhaustive testing on all terms up to a small size (see test U10).
- **Monotonicity.** The argument-monotone lemmas (`unify_mono` and the rest) must hold for the changed `unify`; update their proofs.

## Tests

Add to `Tests.lean` as `#guard`s, next to T1–T8. Numbers are Peano `N.L` values; lists are `List.L N.L`. `ignore x = 1` and `first (x :: _) = x` are new, trivially lifted functions. "Enough fuel" means the smallest fuel at which the flags are all false; report it.

| Test | Query | Expected answers | Expected flags |
| --- | --- | --- | --- |
| U1 | `x =:= 1; y =:= 1; x =:= y; x` (the bug) | 1 | exhaustive |
| U2 | `add x 0 =:= 1; y =:= 1; x =:= y; x` (x decided by narrowing) | 1 | exhaustive at enough fuel |
| U3 | `x =:= x; x` | one open answer `_`, without enumeration | exhaustive at any fuel |
| U4 | `x =:= y; y =:= x; x` | one open answer | exhaustive |
| U5 | `x =:= [1]; y =:= [2]; x =:= y` | none | exhaustive |
| U6 | `x =:= y; x =:= [1]; y =:= [2]` | none | exhaustive |
| U7 | `x =:= succ x` | none, by the occurs check (not by running out of `resolve` fuel) | exhaustive |
| U8 | `xs =:= 1 :: xs` | none | exhaustive |
| U9 | `x =:= succ y; y =:= x` and `x =:= succ y; y =:= succ x` | none, by the occurs check | exhaustive |
| U10 | For every query U1–U9 with three constraints: every permutation of the constraints | the same answers as the original order | the same flags |
| U11 | Reference comparison: for all pairs of `N.L` and `List.L N.L` terms up to size 4 over three variables, the real unifier and the reference unifier agree on success and on the resulting solutions | agreement | — |
| P1 | `let x := coin; (x, x)` | (0, 0), (1, 1) | exhaustive |
| P2 | `x =:= coin; (x, x)` | (0, 0), (1, 1) | exhaustive |
| P3 | `(coin, coin)` | all four pairs | exhaustive |
| L1 | `ignore failed` | 1 | exhaustive |
| L2 | `ignore free` | 1 | exhaustive |
| L3 | `first (1 :: failed)` | 1 | exhaustive |
| R1 | T1–T8 | unchanged answers | flags translated to C4 |

**Measurement M3.** Re-run M1's `add x y =:= 10` query with the C5 stop and record the new totals beside the old ones in the report.

## Acceptance criteria

- [ ] `lake build --wfail` succeeds; all tests above and T1–T8 pass as part of the build.
- [ ] No `sorry`, `partial`, `unsafe`, `implemented_by`, `partial_fixpoint` or `@[extern]` (checked by the existing script and audit).
- [ ] Every lifted definition is still structural and axiom-free (audit R6, R8).
- [ ] Theorems E and A are proved; the existing theorems still hold; theorem U is stated, and proved or covered by U11.
- [ ] M3 is recorded.
- [ ] `doc/reports/REPORT-2.md` is written.

## Out of scope

- Metaprogramming, lifting existing Lean definitions, tier declarations (steps 3–4).
- Constraint theories, `BranchView`, `Step`, checkers, the `undecided` flag's producers (step 5).
- CHR, encapsulated and parallel search (steps 6–7).
- Higher-order functions (D27), except that `ignore` and `first` are first-order.
- Performance work beyond M3: the restart search, list map and path hashing stay as they are.

## What to report back

Write `doc/reports/REPORT-2.md` with:

1. **Status:** each acceptance criterion, met or not.
2. **Design findings:** anything in `doc/DESIGN.md` or in C1–C7 that proved wrong, unworkable or underspecified, with the evidence. This matters most.
3. **Choices made:** every decision this brief didn't fix, and why.
4. **Proofs:** how hard E, A and U were, and any definition that had to change to become provable.
5. **Measurements:** M3, and the fuel thresholds for U2 and the pair tests.
6. **Recommendations** for step 3.

Don't edit `doc/DESIGN.md`; put proposed changes in the report.
