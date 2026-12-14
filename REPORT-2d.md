# Report: KiCS2-for-Lean prototype, step 2d (removing the conditions on exhaustiveness)

14 December 2026 · brief: `doc/TASK-2d.md` · reviews taken into account: `doc/REVIEW-2C-3X.md` sections 2.3–2.6

All five parts of the brief are done, and the optional differential tests (H6, R1) too. Every required theorem is proved, with no hypothesis left over from step 2c. `MergeSpec` is now a theorem (`mergeSpec`). `Good` is discharged for every program built from the hand-lifted functions at `N.L` and `Bool.L`. Theorem E now also covers the list that `Refining.search` reports (E2).

## 1. Status

### 1.1 Acceptance criteria

| Criterion | Status |
| --- | --- |
| `lake build --wfail` succeeds; all tests pass as part of the build | **Met.** All earlier tests give the same answers and flags. The tests that used the unrestricted `search` moved as H4 says (section 3). |
| No `sorry`, `partial`, `unsafe`, `implemented_by`, `partial_fixpoint` or `@[extern]`; audit R6–R8 pass | **Met.** `scripts/check-forbidden.sh`: 40 files clean. `lake test`: 3,634 declarations (after merging step T2), no violations. `scripts/test-checks.sh`: all checks reject their fixtures. |
| M1, M2, G1, G2 proved; `MergeSpec` is not a hypothesis of any final theorem | **Met.** `MergeSpec` remains only as the statement that `mergeSpec` proves. |
| P1 for at least `not.L`, `add.L`, `ensure.L` and `unify`; P2 for the programs it covers | **Met**, and P1 also covers the optional `double.L`, `half.L` and `isZeroSum.L`. |
| The public iterative search requires a refining program (H4); E2 proved | **Met.** |
| B1–B4 and R2 pass; R1 if H6 was done | **Met**, R1 included. |
| `REPORT-2d.md` | This file. |

Axioms: every theorem uses at most `propext`, `Quot.sound` and `Classical.choice`. Audit R7 checks this, and so does `#print axioms` on the headline theorems. `Classical.choice` reaches them from step 2c's rank construction (`wellScoped_add_alias`) and from `simp` lemmas. `N.L.eval_sameAs` uses only `propext` and `Quot.sound`, and `ensure.L_goodN` only `propext`.

### 1.2 Theorems

| Id | Lean name (module) | Status |
| --- | --- | --- |
| M1 | `aliasSpec` (generalised), `mergeSpec : MergeSpec` (`Unification`) | **Proved.** No hypotheses. |
| M2 | `step_spec`, `addBinds_spec`, `addBinds_some_iff` (U1), `addBinds_sat_iff` (U2), `addBinds_wellScoped` (W1) (`Unification`) | **Proved** with the `MergeSpec` argument removed. Hypotheses: `D.WellScoped` and `BindsWS' D bs` (G9). |
| G1 | `N.L.unify_good`, from `N.L.unifyK_good`, `unifySucc_good`, `unifyZero_good`, `bindK_good` (`Goodness`) | **Proved.** `N.L.Good Γ a → N.L.Good Γ b → Bool.L.Good Γ (unify s a b)`, exactly H2. |
| G2 | `Bool.L.unify_good`, from `unifyK_good`, `unifyConst_good`, `bindK_good` (`Goodness`) | **Proved.** |
| P1 | `not.L_good`, `add.L_good`, `double.L_good`, `half.L_good`, `isZeroSum.L_good`, `ensure.L_goodN`, `ensure.L_goodB`, and G1/G2 for `unify` (`Goodness`) | **Proved** for every listed function, at every fuel and supply. No lemma failed as stated. |
| P2 | `T1_good` … `T7_good`, `U1_good`, `U2_good`, `U3_good`, `U4_good`, `U7_good`, `U9a_good`, `U9b_good` (each for every constraint order); `guardedDouble_good`, `guardedAdd_good` (`GoodPrograms`) | **Proved** at every fuel and supply. U5, U6 and U8 are `List.L` programs, which the brief puts out of scope. |
| C2 | `GoodProgram.wellScoped` (W3), `.has_instance` (S3), `.complete` (C1); `T4_complete`; `searchAt_complete`, `theoremE` (`Completeness`, `GoodPrograms`) | **Proved.** No `MergeSpec`. `Good` is discharged for every P2 program. |
| D1 | `sameAs_mem`, `sameAs_sat`, `sameAs_lookup`, `sameAs_hasAlias`, `sameAs_sameLook` (`Accumulated`) | **Proved.** Lookups need both maps well-scoped (keys distinct). Satisfaction does not. |
| D2 | `N.L.eval_sameAs`, `Bool.L.eval_sameAs`, from `SameLook`, `addAliasF_congr`, `checkConstraint_congr`, `probe_congr` (`Accumulated`) | **Proved** for well-scoped maps. |
| D3 | `Refining.probe_value_mono` (`Accumulated`) | **Proved.** Hypothesis: `LawfulProbe`. |
| D4 | `suppressed_covers`, `earlier_answer_covers` (`Accumulated`) | **Proved.** Hypotheses: the program refines, is good at every fuel, and `LawfulProbe` holds. |
| E2 | `Refining.search_complete` (`Accumulated`); `guardedDouble_search_complete`, `guardedAdd_search_complete` (`GoodPrograms`) | **Proved.** If `Refining.search k` reports exhaustive, there is a round `n ∈ rounds k` (the last one run) such that, at every fuel `m ≥ n`, every coherent `σ` and `v` with `sem σ (P m s₀) = value v` are covered by a reported `(a, D)` with `σ ⊨ D` and `Instance σ a v`. |
| H1 soundness | `bindingTestFrom_success`, `bindingTestFrom_inconsistent` (`Unification`) | **Proved** (extra). `success D'` means the list is `BindsWS'` and `addBinds` gives `D'`. `inconsistent p` on a well-scoped map means no coherent valuation satisfies the map and the first `p + 1` bindings. |

### 1.3 What is missing

Nothing the brief requires. Out of scope and not done: proofs for `List.L`, `Pair.L` and `Color.L`, so U5, U6, U8, X6 and the pair programs have no `Good` proof. The model for types without a nullary constructor (Q15) is also not done; section 2.8 says what it would need.

## 2. Design findings

**1. The merge case needs no new fuel, and the fuel bound comes from counting.** `addBind` gives `addAliasF` the fuel `D.length + 1`, and the merge recursion threads the fuel through maps that grow. The proof (`aliasSpec`) carries the *ancestors* of the recursion: the canonical IDs being merged above the current call. Every rank of the current map puts the current canonical ID strictly below each ancestor, so the ancestors are distinct `ctor` keys. Merging only adds `alias` entries (`addAliasF_aliasOnly`), so the `ctor` keys never change. The depth is therefore at most the number of `ctor` entries, which is at most `D.length`. The bound holds for every rank of the current map, not for one fixed rank, which is what lets it survive the map growing during the loop. No definition changed. A tighter fuel, the number of `ctor` entries plus one, would also suffice. Proposed for DESIGN: state the merge's termination this way.

**2. Goodness is compositional, as the design claims, and needs one fact about maps.** P1 composes without exception. Every function's body `f.G k` maps good arguments to a good result whenever its continuation `k` is good in every *larger* scope. The larger scope is needed because narrowing a hole runs `k` under the hole's choice. So the statement to prove per function is "good continuation in every superscope ⇒ good body", followed by induction on fuel. The supporting facts:
- `N.L.Good.mono`: goodness survives extending the scope.
- For the unifiers, "maps only gain decisions" (`decision_extends`): a well-scoped extension of a well-scoped map keeps every decision. It rests on one lemma: canonicalising in the smaller map first changes nothing in the larger one (`canonF_extends`). The proof is a plain induction on the fuel of `canonF`, with no ranks.
- "A successful `ctor` binding decides its ID" (`addBind_ctor_decides`).

With these, H2's "parent first" is exactly `BindsOK.cons`: a binding whose IDs lie in the scope *after* the earlier bindings keeps the guard good.

**3. H2 is right that well-scopedness must not depend on success.** `BindsWS'` only constrains a binding in maps where the earlier bindings were all added, and the proof of G1 relies on exactly that. Nothing more was needed.

**4. The `sameAs` filter did not need changing, and E2 needs less than the chain.** D1 and D2 hold as stated. E2 uses three things:
- D1 only through satisfaction: `sameAs` maps have the same entries, hence the same satisfying valuations, with no well-scopedness needed.
- D3.
- S1, which turns "the earlier answer's map evaluates the later program to the earlier value" into the instance.

E2 never compares the suppressed answer's value with the earlier one, so D2 is proved but unused. One consequence for the design: duplicate suppression is sound for refining programs because a map determines its value (D3 plus S1). Lookup-equality of `sameAs` maps is not what makes it sound.

**5. E2 has to name the last round, and does so existentially.** The brief's "at any fuel `m` at or above the last round's" is stated as `∃ n ∈ rounds k, ∀ m ≥ n, …`. Here `n` is the round the search stopped at. `searchRounds_stop` shows that every reported answer comes from a round at fuel at most `n`.

**6. The brief's field name `at` is a Lean keyword.** `BindingTestResult` uses `illScoped (pos : Nat)` and `inconsistent (pos : Nat)`. Positions count from 0.

**7. A family of small numerals is not a complete oracle for binding lists.** In R1, the 64 valuations that give three variables the numerals 0–3 missed the satisfying witness in 38 cases. Aliasing a variable to a deep argument hole of another creates terms of depth 5 or more. The oracle family now adds, per case, the valuations built from the maps themselves (`valOf`, fill 0 and 1), which satisfy well-scoped maps (U3). H6 says "the family must contain a witness for every case that should succeed". A fixed family cannot guarantee that, but the map's own model can.

**8. Types without a nullary constructor (Q15).** Not changed, as the brief asks. The model (`DecisionMap.model`, U3) gives every undecided in-scope ID the term `app 0 []`. That decodes at every prototype type, because constructor 0 has arity 0 in each. For a type whose constructor 0 takes arguments, or with no nullary constructor at all, the model must give an undecided ID its *type's* default ground term. That needs the map, or the hole, to know each ID's sort:
- either a sort tag on IDs or on `ctor` decisions,
- or a typing context passed to `model`.

S3 would then need `decode (default T) = some _` per type, which is the design's per-type default (Q15). U1–U3 do not change, since they never decode.

**9. P2 for the test queries needed the constraint order too.** `Query.prog perm` reorders constraints by index. `Query.prog_good` proves goodness for every `perm` at once, from goodness of each constraint and of the result. So the U10 permutation tests are covered too.

## 3. Choices made

- **Where the new proofs live.** M1 and H1 are in `Unification.lean`, next to the specifications they complete. Monotonicity, map extension, G1, G2 and P1 are in a new `Goodness.lean`. D1–D4 and E2 are in a new `Accumulated.lean`. P2 and C2 are in a new `GoodPrograms.lean`, which imports `Tests.lean` because the test programs are defined there. The new imports in `KicsLean.lean` come before `KicsLean.Tests`, as the brief asks.
- **`MergeSpec`** is kept as the `def … : Prop` that `mergeSpec` proves, so that step 2c's statement stays visible. Every theorem that took it as an argument now takes nothing in its place (M2, C2). The `Completes` class fields `children_ws` and `simulate` lost their `MergeSpec →` argument too.
- **H4.** `search` is renamed `searchAllRounds` and documented as not a public interface, and why (R2). `Refining.search` is the public iterative search, and `searchAt` the single-round one. The theorem `search_sound` is renamed `searchAllRounds_sound`. `Refining.search_eq` now compares with `searchAllRounds`. `Bench.lean` (M1, M3) calls `searchAllRounds`. T8 moved to `Refining.search` on a new `T3R`, which is T3 with its refinement proof from `add_mono`. The C5 test and "no early stop without a proof" use `searchAllRounds`, as the record they are.
- **H1 replaces `stepsScoped`.** B1 runs each U11 family (single equations up to size 4, pairs up to size 3, 4,000 sampled triples) through `testEqns`, which applies H1 to each equation's bindings on the map the earlier ones built. It checks that none is ill-scoped, and that the sample contains both fully successful and inconsistent sequences.
- **B2's positions.** The W4 maps, read as binding lists in either order, are ill-scoped at position 0. U12's cases are listed with their positions in `illScopedAt`, which is checked to match `illScoped`.
- **B4** uses five merges:
  - `x := 2`, `y := 3`, `x := y`: fails at depth 2, `inconsistent 6`;
  - `x := S(S _a)`, `y := S(S _b)`, `x := y`: succeeds, and `_a` and `_b` get one canonical ID;
  - a list merge that aliases in both directions;
  - a pair merge whose second component conflicts after the first was aliased.

  The oracle checks each successful map: well-scoped, and satisfying every binding under the map-built valuations.
- **R1.** A linear congruential generator draws lists of one to three bindings over three `N.L` variables and their argument holes to depth 2. Three times in four, a drawn binding is preceded by bindings that decide its ancestors as `succ`, so most lists are well-scoped and the rest exercise `illScoped`. The 99 lists that succeed from `[]` are the base maps, all checked well-scoped. Each base map is paired with 12 more lists, which gives 1,188 cases, of which 1,024 are well-scoped and checked against the oracle. The reference unifier is not used. It works on terms, and these cases are raw binding lists.
- **E2's form**: see finding 5.

## 4. Proofs

| Module / part | Lines | Contents | Difficulty |
| --- | --- | --- | --- |
| `Unification`, M1 | ≈ 250 | `AliasOnly`, `ctorKeys`, `AliasSpec`, `aliasArgs_spec` (the loop), `aliasSpec` (fuel induction with ancestors), `mergeSpec` | The hardest part, though less than feared. The key was to quantify the ancestor invariant over *all* ranks of the current map (finding 1), and to prove `canon_le_rank` for arbitrary ranks. |
| `Unification`, H1 | ≈ 110 | `bindingTest` and its two soundness lemmas | Easy |
| `Goodness`, monotonicity and maps | ≈ 300 | `Good.mono`, `canonF_extends`, `decision_extends`, `addBind_ctor_decides`, `ScopeIn.addBinds`, `BindsOK.cons` | Moderate. `canonF_extends` is short once stated over `canonF` rather than `canon`. |
| `Goodness`, G1, G2 | ≈ 220 | `bindK_good`, `unifyZero_good`, `unifySucc_good`, `unifyK_good`, `unifyConst_good` | Mechanical once `BindsOK` and `KOK` were fixed: induction on the goodness of one argument, with the continuation's goodness in every superscope. |
| `Goodness`, P1 | ≈ 200 | the narrowing lemmas into each result type; one `G` lemma and one fuel induction per function | Mechanical |
| `GoodPrograms` | 230 | P2, C2, E2 instances | Easy. A small tactic macro handles the query constraints. |
| `Accumulated` | 446 | D1–D4, E2, `searchRounds_stop` | D2 is long but mechanical. E2 is short. |
| Tests | +290 | B1–B4, R1, R2, T8 moved | — |

**Definitions changed:** none. The only renames are H4's: `search` became `searchAllRounds` and `search_sound` became `searchAllRounds_sound`.

## 5. Recommendations for step 3i

For each generated program, the `Good` proof and the refinement proof should then be mechanical. The generator should emit the following.

**Per lifted type `T.L`**:
1. `T.L.Good : Scope → T.L → Prop`, with the uniform shape of `N.L.Good`: constructors take good fields, `choice` extends the scope per branch, `hole` and `choice` IDs are `InScope`, and `guard` needs `GuardOK`.
2. `T.L.Good.mono`, by induction (copy of `N.L.Good.mono`).
3. `T.L.narrow_good` into each result type `U.L` that some function narrows `T` into. It should take `KGood T.L.Good Γ k` and return `U.L.Good Γ (T.L.narrow i k)`. Better: make goodness a class over result types, with `cut`, `fail`, `choice` and `guard` as fields, so that one generic lemma per narrowed type covers every result type. That would also replace the four hand-written variants (`narrow_goodN`, `narrow_goodB`, …).
4. For the unifier: `T.L.bindK_good` and `T.L.unifyK_good` in the form of `N.L.bindK_good` and `N.L.unifyK_good`. They are inductions on goodness of the first argument, using `BindsOK.cons`, `post_cons_ctor` and `post_cons_sub` for each emitted binding. Constructors with several arguments thread the continuation (`List.L.bindK`). That needs `KOK` strengthened to remember that the scope after the continuation's bindings contains the scope before them (`post Γ bs ⊆ post Γ' bs'`), which `N.L` and `Bool.L` never needed.
5. `T.L.probe_congr` (D2) if `sameAs` is kept, though E2 does not need it (finding 4).
6. The `ApproxOrder` and `LawfulProbe` instances (already generated in shape in step 2b).

**Per lifted function `f`**:
1. `f.G_good : Good Γ x → (goods of the other arguments) → KGood Γ k → Good Γ (f.G … k x)`, by induction on goodness of the scrutinised argument. Its cases are fixed by the five extra constructors:
   - `choice` → `.choice` with `.mono (.choice _ _)` on everything else;
   - `hole` → `narrow_good`;
   - `guard` → `.guard`;
   - `fail` and `cut` → themselves.

   Only the original constructors' cases depend on the body, and they are compositions of the callees' `_good` lemmas.
2. `f.L_good` by induction on fuel: `cutK` at 0, and `f.L n` (with the other arguments' `.mono`) as the continuation.
3. `f.L_mono` (argument-monotone, already in the step 2b shape), which gives the program's `Refining` proof.
4. For mutual groups (`half`, `half₂`), one conjunction per group, as `half.G_good` does.

**Per program:** `P_good n s` by composing the `_good` lemmas, and `P.refines` by composing the `_mono` lemmas. Then `Refining.search_complete` applies with no further obligation.

**Shared scope lemmas.** Step T2 (`RigidProofs.lean`, merged while this PR was open) defines its own `Scope.Sub`, `InScope.mono`, `BindsScoped.mono`, `GuardOK.mono` and `ScopeIn.anti`, with the same meaning as this step's. Both modules sit in one library, so the names clashed. The brief keeps the T2 files out of this step, so this step's copies are renamed `Scope.Incl` and `*.mono_incl` / `ScopeIn.anti_incl`. Step 3i should move one copy into a shared module (for example `Scope.lean`) and have both use it.

### Proposed changes to `doc/DESIGN.md` (not edited)

- The merge case of unification is proved (M1). Its termination comes from counting `ctor` keys (finding 1). The unification specification and the exhaustiveness theorems now have no open obligation on `N.L` and `Bool.L`.
- Goodness of generated programs is compositional by the per-function lemma shape above (finding 2). The generator's proof obligations are the per-type and per-function lemmas of section 5.
- The public iterative search takes a `Refining` program (H4). Its accumulated list is covered by E2. Duplicate suppression is justified by "a map determines its value for refining programs", not by lookup-equality (finding 4).
- Q15: the model needs sorts on IDs to build instances at types without a nullary constructor (finding 8).
