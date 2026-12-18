# Report: step V4 (the correspondence generated: completeness and soundness of the pairing)

18 December 2026 · brief: `doc/TASK-V4.md` · design: `doc/DESIGN.md` D34, D38, D41, L15, L16, L22, Q26 · code: `Cleap/Bridge/PairGenRules.lean`, `Cleap/Meta/PairTarget.lean`, `Cleap/Meta/PairGen.lean` (new) · tests: `Cleap/Bridge/PairGenPins.lean` (C1), `PairGenDryRun.lean` (the hand dry run), `PairGenTests.lean` · trace: `doc/TRACE.md` §62

**Status: DRAFT for the design review after V4.3.** V4.0 to V4.3 done; V4.4 (registration) not started.

> **The pairing is generated.** `#logic_pairing q` emits `q.cmpF : CmpF q.ctx [] .nil (source% q) fun n => (q.L n Supply.root).toRef` and `q.snd : ∀ n σ, Coherent σ → Snd σ .nil (source% q) (q.L n Supply.root).toRef` for `call5`, `call6`, `call6U` and `predQ`, with no rule chosen by hand. Each is the statement of the hand proof it replaces (H8, checked by `type_of%`). The four coverage theorems are one application of `covered_of_cmpF` to seven generated arguments each, and apply no pairing rule (C1's pin after V4.3). The mutants `call5M` and `call4M` are refused against their originals' source terms, at the first subterm that differs.

## 1. Criteria, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| V4.0 / C1 | Done | `Cleap/Bridge/PairGenPins.lean`: the hand proofs' rule applications and hand lemmas, pinned (`call5_cmpF` 5, `call5_snd` 3, `body_cmpF` 2, `call6_cmpF` 7, `call6U_cmpF` 7, `predQ_cmp` 10). After V4.3: the four `*_covered_gen` route theorems apply 0 rules (`PairGenTests.lean`) |
| Dry run | Done | `PairGenDryRun.call5_cmpF'`: `call5_cmpF` re-proved from generic lemmas only (no `addV_cmpF`, `letCmp_add₂`, `Supp.addR`, `addR_refines`); `example : call5_cmpF' = call5_cmpF := rfl` |
| G1 | Done | `call5.cmpF` (30 rule applications), `call5.snd` (13) |
| G2 | Done | `call6.cmpF`/`.snd` (34/18), `call6U.cmpF`/`.snd` (34/18) |
| G3 | Done | `predQ.cmpF`/`.snd` (12/11): the case at fuel 1 in `Cmp` (`Cmp.case`, `Cmp.letVar`, `Cmp.atom`) |
| G4 | Done | `call5_covered_gen`, `call6_covered_gen`, `call6U_covered_gen`, `predQ_covered_gen`: `covered_of_cmpF q.R q.cmpF q.natOnly q.good q.typed q.keyCons q.legal q.bbranching`, each of the hand theorem's type |
| G5 | Done | `call5_run_sound`: every candidate of every round that holds under a coherent `σ` with an instance `w` has `w = 4m`; from `call5.snd`, `searchP_sound` and `call5_obs`, no table |
| G6 | Done | `call6U_only_zero_gen`, from `call6U.snd` and the source lemma `call6U_derives` |
| G7 | Done | Both readings: `call5M` against `call5`'s source term and `call4M` against `call4`'s are refused (pinned differ reports); `call5M`'s own pairing is generated and `call5M_obs_two : Obs (source% call5M) 2` follows from `call5M.snd` |
| C2 | Done | `t6` refused: "a guard on strict equality `=:=` (a unification)" |
| C3 | Done | `twoMinusOne` refused at the checked conditional; `boolQ` refused: "the query's result is not a number" |
| C4 | Done | A hand-built program (`C4H`) with two choices from site 1, paired against `c4x`'s source: the disjointness goal `¬ site 1 root ∈ [site 1 root]` fails, and the message names both choices with their source subterms |
| C5 | Done | `dbl`'s argument is shared once (`call5.cmpF`: one `CmpF.letF`); `c5i := ign (… =:= …)`, whose ignored argument is a unification, is generated through `CmpF.letDrop`/`Snd.letDrop` with `Demandless.nzero`: the argument is never translated |
| C6 | V4.4 | |
| C7 | Done | Every generated proof depends on at most `propext` and `Quot.sound`, pinned; `add.toRef_rec` on `Quot.sound` only; `call5.natOnly` on none |

## 2. Design findings

**F1. One translation, two emitters; the halves share the target correspondence, not rules** (Fable's ruling, confirmed). The translation `tgt` (`PairTarget.lean`) is a function of a source term, its environment's target terms and the fuel, over a root table allocated once, outside every binder. It runs once at the top to predict `q.T`; the two emitters (`PairGen.lean`) call it again under the environments the rules give them (`A i`, a step's `p`, `q`) and apply each rule goal-directed: named arguments (`A`, `B`, `X`, `tz`, `st`, roots) from the translation, the rest by unifying the rule's conclusion with the goal. A separate annotated tree was not needed. Deviation from the ruling's wording ("annotated tree"), not its content.

**F2. The soundness emitter has no side goals** beyond `rfl` for variables and an atom's operands (`OpsRel.cons`/`nil` with `rfl` fields). Completeness carries all of H3's obligations: root typing (`rfl`), freshness (`decide` on literal lists), supports (structural), and monotonicity (reference-level).

**F3. Every side goal of the four targets is in Fable's table.** Supports: `Supp` constructors, `Supp.recL`, `Supp.caseL`, `Supp.choice2`, the environment's support (`SuppEnv` projections), `Supp.mono_append`. Monotonicity: `Approx.refl`, hypotheses, `Approx.succ`, `recL_mono_all`; `choice2_mono` is in the table and not yet exercised. `ensure`/`linAtom` monotonicity was not needed: no guard sits inside a fuel-dependent bound term of the four targets.

**F4. H4's wording.** Monotonicity in the argument comes from the generic `recL_mono_all` (jointly monotone in fuel, scrutinee, zero branch and step), not from transporting `f.L.mono`. The per-recursion lemmas `addR_mono₂`, `addR_refines`, `letCmp_add₂` are not used by any generated proof.

**F5. Recursive callees: `f.toRef_rec` from `f.G`'s equation lemmas, all fields `rfl`.** The ruling derives `z'`/`st'` from the translation of `f`'s open reading; the reader reads a recursive declaration only at its calls (`source% add` refuses), so the generator reads `f.G`'s equations at `zero` and `succ` (`getEqnsFor?`), abstracts the recursive call, and pushes `toRef` through the number constructors. `IsRecP`/`IsRecLP` (`PairGenRules`) put the fixed parameter into the statement (`k b` at a hole), so the generated function's fields are all `rfl` and no congruence lemma per function (`addG_congr`) is needed. Limits: exactly one fixed parameter, no supply; a changing parameter is refused. The prediction and the normal form still meet on the reference side (`recL tz st n ts`), so the two readings agree for `add`.

**F6. One simp per query, one unification.** The normal form unfolds `q.L` and its non-recursive callees (found through `generatedExt`) and rewrites with `f.toRef_rec`, `M.toRef_case`, `toRef_choice2`, `toRef_ensureL` and the round trips. `q.toRef_eq`'s proof is the simp proof; its right side is `q.T n` up to unfolding. Generation of all four queries takes about a second, kernel included; no `decide +kernel`, no heartbeat option.

**F7. Roots stay in the program's terms** (`Supply.site 0 Supply.root`, not `[0]`); `decide` evaluates them on literal lists, the typing side goal (`S p = some (.data .nat)`) is `rfl`.

**F8. The differ** reports the first structural mismatch and the source subterm whose prediction contains it. For `call5M` against `call5`: predicted `.hole (.prog ?p)` (the one shared unknown, already assigned), the program has a second hole `idAt 1`; the source subterm is the second use of `b`. Unassigned roots show as metavariables because the failed unification is rolled back; a more readable report would rerun the unification incrementally.

**F9. `NatOnly` generated too** (`q.natOnly`, by unfolding the context's `.ctxR` tables transitively and splitting), so G4's seventh argument is generated. `predQ_natOnly`, by hand in S5, is replaced; `natOnly_tac` failed on it because it doesn't unfold the callee's table.

**F10. `Demandless`: only `nzero`.** A body other than `nzero` that ignores its variable still translates the bound term; C5's ignored unification would be refused there.

**F11. The `Cmp` mode is exercised only by `predQ`'s case** (fuel 1). A recursion inside a case, or a case whose subtree recurs, is refused (no `CmpF.case`).

**Deferred.** H2's open forms (`Tm Γ` with an environment, for a declaration with parameters). V4.4.

## 3. Proposals to `doc/DESIGN.md`

(after the review)
