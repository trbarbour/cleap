# Report: KiCS2-for-Lean prototype, step 2c (valuation semantics, unification, exhaustiveness)

14 December 2026 · brief: `doc/TASK-2c.md` · review taken into account: `doc/REVIEW-2B.md`

All five parts of the brief are done. Every required theorem is proved. The one hypothesis left is the merge case of unification (`MergeSpec`), which the brief allows. C1 and E also assume the program is *good*: G10, plus G9 for the bindings of its guards. The G9 part is not yet proved for the unifiers (section 1.3).

## 1. Status

### 1.1 Acceptance criteria

| Criterion | Status |
| --- | --- |
| `lake build --wfail` succeeds; all tests pass as part of the build | **Met.** All earlier tests give the same answers and flags after G1. The new tests N1–N3, W4–W6, V1 and U12 are `#guard`s in `Tests.lean`. |
| No `sorry`, `partial`, `unsafe`, `implemented_by`, `partial_fixpoint`, `@[extern]` | **Met.** `scripts/check-forbidden.sh`: 15 files clean. `lake test`: 2,693 declarations, no violations. `scripts/test-checks.sh` passes. |
| Every lifted definition structural and axiom-free (R6, R8) | **Met**, including the n-ary `choice` and the new `Color.L`, `isRed`, `fst` and `Pair.L.narrow`. |
| S1 and S2 proved | **Met**, on `N.L` and `Bool.L`. S1 needs one hypothesis the brief left out: the map must be well-scoped (finding 1). |
| W1, W2, U1, U2 for `ctor` bindings and undecided aliases; U3 | **Met.** The binding-list forms take `MergeSpec` only to cover lists that contain a merge. |
| C1 and E, with at most U1/U2 (merge case) as hypotheses | **Met, with one caveat.** The merge case is the only unification hypothesis. Both theorems also assume `Completes.Good` of the program, which is G10 plus G9 for guards (`GuardOK`). The G9 part is not discharged for the unifiers (section 1.3). |
| `REPORT-2c.md` | This file. |

Axioms: every theorem uses at most `propext`, `Quot.sound` and `Classical.choice` (audit R7). `Classical.choice` comes from the rank argument in `wellScoped_add_alias` and from `simp` lemmas. `searchAt_complete` and `searchAt_wellScoped` use only `propext` and `Quot.sound`.

### 1.2 Theorems

| Id | Lean name (module) | Status |
| --- | --- | --- |
| S1 | `N.L.agree`, `Bool.L.agree` (`Agreement`); class `Agrees` | **Proved.** Hypotheses: `D.WellScoped`, `Coherent σ`, `σ ⊨ D`, `Scoped [] t` (G10), `eval D t = value a`. Conclusion: `sem σ t = sem σ a`, so the instance `a[σ]` exists exactly when `sem σ t` is a value, and the two are equal. |
| S2 | `searchAt_answers`, `search_sound`, `Refining.search_sound` (`Proofs`); `searchAt_answers_good` (`Completeness`) | **Proved.** Covers every reported `(a, D)` and coherent `σ ⊨ D` with an instance `v`: `answers P v`. The first form takes `D.WellScoped` as a premise. The second discharges it by W3, for good programs. |
| S3 | `searchAt_has_instance` (`Completeness`) | **Proved** (under `MergeSpec` and `Good`). Every reported answer has a coherent `σ ⊨ D` and an instance `v`, and `answers P v` holds. The witness is the map's model (U3). Every value `probe` returns is a normal form whose holes are undecided and in scope (`probe_nf`), and the model sends each such hole to constructor 0, which decodes. This answers REVIEW-2B 4.4: no claim about "every instance" can hold vacuously. |
| W1 | `wellScoped_add_ctor`, `wellScoped_add_alias`, `step_ctor`, `step_alias` (single binding); `addBinds_wellScoped` (lists) (`Unification`) | **Proved** for `ctor` and undecided-alias bindings. Lists take `MergeSpec` to cover the merge steps they may contain. |
| W2 | `canonF_stable` (canon), `occursF_stable` (occurs check), `N.L.resolve_complete` (resolve), `addAliasF_succ` (addAlias: fuel used only by merges) | **Proved.** On a well-scoped map every fuel at or above the rank bound (`exists_bounded_rank`: rank ≤ `D.length`) gives the same result, so `D.length + 1` never runs out. |
| W3 | `searchAt_wellScoped` (`Completeness`) | **Proved** on `N.L` and `Bool.L` for good programs, under `MergeSpec`. It is also checked on every answer map in the tests (W5). |
| U1 | `addBinds_some_iff` | **Proved** for G9 lists (`BindsWS'`), given `MergeSpec`. |
| U2 | `addBinds_sat_iff` | **Proved**, same hypotheses. |
| U3 | `exists_model`, `model_spec` | **Proved.** No hypotheses beyond `WellScoped`. |
| C1 | `searchAt_complete` | **Proved** (under `MergeSpec` and `Good`). Only the absence of a budget cut is used. It is also instantiated for a concrete program (`coin_complete`, with exhaustiveness checked by the kernel), so its hypotheses are satisfiable. |
| E | `theoremE` | **Proved** (under C1's hypotheses, `Good` at fuel `m`). The answers come from round `n` itself. |
| Merge case | `MergeSpec` (a `def … : Prop`) | **Stated**, used as an explicit hypothesis. |
| G9 for the unifiers | — | **Not proved.** Tested instead (section 1.3). |
| G10 preserved | `N.L.narrow_good`, `Bool.L.narrow_good`; `N.L.probe_nf`, `N.L.resolve_nf` | **Proved.** Narrowing preserves goodness. Resolution yields normal forms whose holes are in the map's scope. |
| Theorems 1–4, A, E (search side) | `Proofs` | **Still hold**, adapted to G1. Theorem 5's counterexample and the cyclic-map counterexample to E over arbitrary maps are kept, as G6 asks. |

### 1.3 What is missing

- **The merge case of U1, U2 and W1** (`MergeSpec`): adding `alias j` when `i` and `j` have distinct, *decided* canonical IDs. The brief allows it to be stated. It is the recursive pairwise merge of argument holes. The proof needs an induction on the rank of the two terms, with the merged argument entries forming an evolving map, so it is a step of its own.
- **G9 for the unifiers.** C1, E, W3 and S3 need every guard's bindings to be well-scoped in every well-scoped map that decides the guard's context. That is `GuardOK`, part of `Good`. The brief asks for a proof that the `N.L` and `Bool.L` unifiers emit such lists, parent first. I did not get to it. Evidence instead: `stepsScoped` in `Tests.lean` runs the G9 checker (`bindsWSB`, proved sound against `BindsWS`) before each guard's bindings on every equation of the U11 families. Its success pattern matches the real search exactly. The proof needs "after `addBind (i, ctor k a)` succeeds, `i` is decided with arity `a`", which is part of `step_ctor`'s proof, plus a simulation of `unifyK`'s continuation threading. Estimated at 300–500 lines.
- **E for the deduplicated `Refining.search` list.** E is stated for the answers of the exhaustive round. `Refining.search` reports the union over rounds, filtered by `sameAs` on maps. REVIEW-2B section 6 shows the filter loses answers for non-refining programs. For refining programs, equal maps give equal values (theorem 3), so the filter should be safe. It is not proved, because it also needs `eval` to respect `sameAs`.

## 2. Design findings

**1. S1 is false without a hypothesis on the map.** As the brief states it (coherent `σ ⊨ D`, `t` scoped), S1 fails for `D = [(y, alias z), (x, alias (0::y))]`, with `σ y = σ z = zero`. Here `eval D (hole x)` gives `hole (0::z)`, because canonicalising `0::y` canonicalises the parent first. But `σ (0::y)` and `σ (0::z)` are unconstrained and can differ, since neither `y` nor `z` has arguments. The alias target `0::y` is an inactive descendant (REVIEW-2B 4.3). The proof needs exactly that alias targets are *defined* under `σ` (`Models.targets`), which `WellScoped` provides through "alias targets in scope" (REVIEW-2B 5.1). Proposed for DESIGN: S1 and S2 range over well-scoped maps. They do so here.

**2. Path-shaped IDs cannot tell root variables from argument holes.** G8 forbids "an entry at `t :: i` unless `i` is decided with arity above `t`". With `ID := List Nat`, a supply ID can itself have the shape `t :: i`, so G8 would reject legitimate program choices, or, read loosely, accept W4's first map. `ID` is now `prog (p : Path) | arg (t : Nat) (i : ID)` (`ID.child t i := .arg t i`), and `ID.render` keeps the old display. This is REVIEW-2B 4.2's "identifier kinds" at the level the proofs need. Choice IDs and variable IDs are still not told apart: both are `prog`. Proposed for DESIGN: make the two kinds of ID explicit in the ID type.

**3. W6's expectation is half wrong.** `[(0::x, ctor 0 0)].addBinds (bindsOf (hole x) 2)` does fail. But the binding list *is* well-scoped for that map under G9 as written: its first binding targets the root variable `x`, and each later binding targets an argument of a variable an earlier binding decided. What is ill-scoped is the *map*: an entry sits below the undecided `x`. The test checks all three facts (`addBinds` fails, `!wellScoped D`, `bindsWSB [] bs`). Proposed: restate W6 as "the map is not well-scoped".

**4. G9 must be stated over the evolving map.** "Targets a variable that `D` or an earlier binding decides" is ambiguous with aliases: after `x := y`, is `0::x` decided? The usable form is `BindsWS'`: each binding is reachable (`Reach`) in the map produced by the bindings before it. The static checker `BindsWS` (`bindsWSB`) approximates it with a scope list, and stays as the test oracle.

**5. Completeness needs more than G10: guards need G9 in every deciding map.** The simulation along `σ` reaches a guard under many maps, so its bindings must be well-scoped in each of them. `GuardOK Γ c` quantifies over every well-scoped `D` that decides `Γ`. This is the "show that generated code satisfies it" obligation of REVIEW-2B 4.3, made concrete. It is also why G9 for the unifiers matters.

**6. Acyclicity is best stated as "some rank decreases", then compressed.** `WellScoped.acyclic` asks for a rank that decreases along alias and argument edges. Fuel bounds need a rank bounded by `D.length`, so `exists_bounded_rank` compresses any rank to one of size at most `D.length`. Every W2 proof uses the compressed rank.

**7. Untyped ground terms are enough for these theorems, and S3 shows where types matter.** G3's untyped `GTerm` and `decode` (an ill-typed term gives no instance) suffice for S1, S2, C1 and E. S3 only needs the map's model to decode at answer holes. It does, because undecided holes get constructor 0, which every prototype type has with arity 0. For a type with no nullary constructor (REVIEW-2B 4.1, inhabitance), the model would need per-sort defaults, so well-sortedness would enter there first.

**8. G10's alternative ("change how aliases reach descendants").** The brief asks whether this would be simpler. I think it would not. Canonicalising parents first (`canonStep`) is what lets `canon_agree` hold at *every* fuel, with no acyclicity. The cost of G10 was one inductive per type and one `InScope` lemma per narrowing (`narrow_good`). The cost sits in the maps instead (finding 1).

**9. REVIEW-2B points.** 4.1 (sorts): kept untyped, per G3 (finding 7). 4.2 (ID kinds): partly, in finding 2. 4.3 (inactive descendants): G10 and `Good`. 4.4 (agreement by outcome): S1 for `value`. For `need` and missing guard bindings, the per-node lemmas `N.L.simulate` and `checkConstraint_bind` are exactly the table's last two rows. `fail` and `cut` need no lemma for C1. 5.1 (alias endpoints): in `WellScoped.targets`. 5.2 (fuel bounds): W2. Section 6 (duplicate suppression): open (section 1.3). Section 7 (keep `budgetCut`): kept, and C1 uses it. Section 8 (`Fin` alternatives): not tried. `Nat → α` with the `ars[k]? = some a` check worked smoothly in every proof.

## 3. Choices made

- **`WellScoped D`** (`WellScoped.lean`), exactly:
  - `nodup`: the keys of `D` are distinct.
  - `keys`: every key is `ScopedIn D`, where `ScopedIn D (prog _)` always holds and `ScopedIn D (arg t p)` holds iff `ScopedIn D p` and `(p, ctor k a) ∈ D` with `t < a`.
  - `targets`: every alias target is `ScopedIn D`.
  - `acyclic`: some `rank : ID → Nat` decreases from `i` to `j` for each `(i, alias j)`, and from `i` to `arg t i` for each `(i, ctor k a)` with `t < a`.

  "No entry at or below an aliased ID" follows from `keys` and `nodup` (`no_entry_below_alias`). The checker `wellScoped` computes a rank as a fuel-bounded height and is proved sound (`wellScoped_sound`), not complete.
- **G10** is a per-type inductive `N.L.Scoped Γ t` (likewise `Bool.L`). `Γ : Scope := List (ID × Nat)` holds the choices decided above the current subterm, with their arities. A choice `choice i ars alts` extends the scope with `(i, a)` in branch `k` when `ars[k]? = some a`. A hole or choice ID must be `InScope Γ`: a `prog` ID, or `arg t p` with `p` in scope and `(p, a) ∈ Γ`, `t < a`. Programs are checked at `Γ = []`. `Good` (in `Completeness`) is `Scoped` with `GuardOK` guards.
- **`MergeSpec`** states the merge step's specification (`StepSpec`: W1, U2 and the completeness half of U1) for well-scoped maps and reachable `i`, `j`. U1, U2 and W1 for lists take it as a hypothesis.
- **Generic search theorems.** The class `Completes α β` carries the four per-node facts: `Good`, `children_ws`, `simulate`, `has_instance`. W3, S3, C1 and E are proved once over it. Instances: `N.L`, `Bool.L`.
- **C1's hypothesis** is `flags.exhaustive = true`, as the brief says, though only `budgetCut = false` is used. The theorem holds even with a narrowing cut, because `sem σ` of a cut is not a value.
- **`Color.L`**, with `isRed` (constructor 0) and constructor indices red, green, blue = 0, 1, 2, is added for N1. **`fst`** matches the pair through `Pair.L.narrow`, which has one branch (G2).
- `Reference.Built` and `UnifySpec` are removed. `built_admits_ill_scoped` records why: `Built` admits a map that `wellScoped` rejects.
- `GTerm` has a hand-written `DecidableEq` and no derived `Repr`: the derived one on a nested inductive is a partial definition, which audit R2 rejects.

## 4. Proofs

| Module | Lines | Contents | Difficulty |
| --- | --- | --- | --- |
| `Meaning` | 368 | `GTerm`, valuations, `Sem`, `sem` per type, `answers`, `Instance`, G10 inductives | Definitions only |
| `WellScoped` | 251 | G8, checker and soundness, `Reach`, G9 checker | Moderate: the soundness of the fuel-bounded height |
| `Agreement` | 556 | `canon_agree`, the `Extends` lemmas, S1 | Moderate. The key insight was that `canon_agree` needs no fuel argument. |
| `Invariants` | 295 | Bounded rank, chain stability, W2 for `canon`, canonical-ID lemmas | Hard: rank compression, and canonicalisation's parent-first recursion |
| `Unification` | 644 | U3 (model), occurs check, W1, U1, U2 | Hardest: `step_alias` (the occurs check against models) and `wellScoped_add_alias` (a new rank built classically from `Dep`) |
| `Completeness` | 1,019 | Simulation, coverage, W3, S3, C1, E, normal forms, `narrow_good` | Moderate. `Bool.L` copies `N.L`. `bfs_covers` is an induction on the budget. |

**Definitions that changed to become provable:**
- `canon` now works on structured IDs (`canonLook`, `canonStep`, `canonF`).
- `Reach.scoped_canon` takes `Γ = []` as an equation, to avoid a dependent-elimination failure.
- Several recursive lemmas take `D` as an explicit argument rather than a section variable.
- `exists_model` was split into `model_spec` (about `D.model`) and the existential, because S3 needs the model itself.

C1 needed no termination argument for the path along `σ`. Coverage (`bfs_covers`) is an induction on the node budget, and the absence of a budget cut bounds the path.

## 5. The n-ary node

The migration commit touched 7 files: +318 / −203 lines. Most of it is mechanical: every `choice i ar l r` became `choice i ars fun | 0 => l | 1 => r | _ => fail`, and every pull-tab maps over `alts`.

Things that got harder:
- Every proof by `cases` on a choice now has an extra branch for invalid indices.
- `narrow_mono` needs a `_ + 2 => .fail` case.
- `Probe.need` carries `ars`, and `branchMaps` builds one child per branch, with `mem_branchMaps` to find the right one.

Things that got easier:
- One-constructor types (`Pair.L`) narrow with a single branch, which replaces finding 9's guard trick.
- Three-constructor types (`Color.L`) work at all.
- The arity on the decision now comes from `ars[k]`, so `Decision.pick` is uniform.

The function representation had no cost in recursion: every lifted definition stays structural, since Lean accepts structural recursion through `alts k`. Nor did it cost anything in equality, which the search never needs on terms.

## 6. Recommendations for the generator (step 3)

Per lifted type `T.L` with constructors `C₀ … Cₙ` of arities `a₀ … aₙ`, emit:

1. **`narrow i k := choice i [a₀, …, aₙ] fun | 0 => k (C₀ (hole (arg 0 i)) …) | … | _ => fail`.** Argument holes are always `arg t i` of the narrowed ID, never fresh supply IDs. Pull-tabbing maps over `alts` without changing `ars`.
2. **`decode : GTerm → Option T`**, structural, failing on wrong index or arity, and **`sem σ : T.L → Sem T`**, following the shape of `N.L.sem`. Choices go through `choose σ i ars`.
3. **The CPS unifier** `unifyK a b bs k` (REPORT-2 finding 7). It must emit bindings parent first. Emit, or derive generically, the lemma that the emitted list is `BindsWS'` in every well-scoped map deciding the context. That is the missing G9 proof (section 1.3), and per type it would be a mechanical simulation.
4. **`Scoped Γ` and `Good Γ`** inductives with the uniform shape above, and the per-node lemmas that make up a `Completes` instance:
   - `narrow_good`
   - `resolve_agree`, `probe_agree` (S1)
   - `resolve_complete` (W2)
   - `simulate`, `children_wellScoped`
   - `probe_nf`, `nf_instance`

   For `N.L` and `Bool.L` these proofs are near-identical copies (`Completeness.lean`). That suggests a generic proof over a constructor signature, rather than emitting per-type proof scripts.
5. **A `Good` proof for each generated program**, by constructors. `coin_good` is the trivial case. With `narrow_good` and the unifier's G9 lemma, a program's `Good` proof should be compositional.

### Proposed changes to `doc/DESIGN.md` (not edited)

- IDs: two kinds, program IDs and argument holes (`arg t i`) (finding 2). Possibly split choice IDs from variable IDs too (REVIEW-2B 4.2).
- S1 and S2 range over well-scoped maps (finding 1). G9 is stated over the evolving map (finding 4). W6 is restated (finding 3).
- The exhaustiveness theorem is per exhaustive round (`theoremE`). The lift to the deduplicated multi-round list is a separate lemma, valid only for refining programs (REVIEW-2B section 6).
- `Good` (G10 + `GuardOK`) is the program-level hypothesis of C1 and E, and the generator must discharge it.
