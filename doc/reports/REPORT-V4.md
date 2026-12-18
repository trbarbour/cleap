# Report: step V4 (the correspondence generated: completeness and soundness of the pairing)

18 December 2026 · brief: `doc/TASK-V4.md` · design: `doc/DESIGN.md` D34, D38, D41, L15, L16, L22, Q26 · code: `Cleap/Bridge/PairGenRules.lean`, `Cleap/Meta/PairTarget.lean`, `Cleap/Meta/PairGen.lean`, `Cleap/Bridge/PairGenReg.lean` (new) · tests: `Cleap/Bridge/PairGenPins.lean` (C1), `PairGenDryRun.lean` (the hand dry run), `PairGenTests.lean` · trace: `doc/TRACE.md` §62

**Status: complete** (V4.0 to V4.4). Design review with Fable after V4.3 (no escalation); its three fixes are in (atomic emission, `from` checks only, an existing name is refused). **C6 is met in substance, not in the letter**: `call5`'s coverage record lists 3 hand items, down from 34, and none is specific to the query (see §1).

> **The pairing is generated.** `#logic_pairing q` emits `q.cmpF : CmpF q.ctx [] .nil (source% q) fun n => (q.L n Supply.root).toRef` and `q.snd : ∀ n σ, Coherent σ → Snd σ .nil (source% q) (q.L n Supply.root).toRef` for `call5`, `call6`, `call6U` and `predQ`, with no rule chosen by hand. Each is the statement of the hand proof it replaces (H8, checked by `type_of%`). The four coverage theorems are one application of `covered_of_cmpF` to seven generated arguments each, and apply no pairing rule (C1's pin after V4.3), and they are the registered coverage of the four queries (`PairGenReg.lean`). The mutants `call5M` and `call4M` are refused against their originals' source terms, at the first subterm that differs.

## 1. Criteria, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| V4.0 / C1 | Done | `Cleap/Bridge/PairGenPins.lean`: the hand proofs' rule applications and hand lemmas, pinned (`call5_cmpF` 5, `call5_snd` 3, `body_cmpF` 2, `call6_cmpF` 7, `call6U_cmpF` 7, `predQ_cmp` 10). After V4.3: the four `*_covered_gen` route theorems apply 0 rules (`PairGenTests.lean`) |
| Dry run | Done | `PairGenDryRun.call5_cmpF'`: `call5_cmpF` re-proved from generic lemmas only (no `addV_cmpF`, `letCmp_add₂`, `Supp.addR`, `addR_refines`); `example : call5_cmpF' = call5_cmpF := rfl` |
| G1 | Done | `call5.cmpF` (30 rule applications), `call5.snd` (13) |
| G2 | Done | `call6.cmpF`/`.snd` (34/18), `call6U.cmpF`/`.snd` (34/18) |
| G3 | Done | `predQ.cmpF`/`.snd` (12/11): the case at fuel 1 in `Cmp` (`Cmp.case`, `Cmp.letVar`, `Cmp.atom`) |
| G4 | Done | `Cleap/Bridge/PairGenReg.lean`: `call5_covered_gen`, `call6_covered_gen`, `call6U_covered_gen`, `predQ_covered_gen`: `covered_of_cmpF q.R q.cmpF q.natOnly q.good q.typed q.keyCons q.legal q.bbranching`, each of the hand theorem's type and registered `@[logic_capability q covered]` (the later registration replaces the hand one; `predQ`'s coverage is registered for the first time) |
| G5 | Done | `call5_run_sound`: every candidate of every round that holds under a coherent `σ` with an instance `w` has `w = 4m`; from the generic `sound_of_snd` (`PairGenRules`: a generated `Snd` for every fuel and coherent valuation makes every such instance an observation), `call5.snd` and `call5_obs`, no table |
| G6 | Done | `call6U_only_zero_gen`, from `sound_of_snd`, `call6U.snd` and the source lemma `call6U_derives` |
| G7 | Done | Both readings: `call5M` against `call5`'s source term and `call4M` against `call4`'s are refused (pinned differ reports); `call5M`'s own pairing is generated and `call5M_obs_two : Obs (source% call5M) 2` follows from `call5M.snd` |
| C2 | Done | `t6` refused: "a guard on strict equality `=:=` (a unification)" |
| C3 | Done | `twoMinusOne` refused at the checked conditional; `boolQ` refused: "the query's result is not a number" |
| C4 | Done | A hand-built program (`C4H`) with two choices from site 1, paired against `c4x`'s source: the disjointness goal `¬ site 1 root ∈ [site 1 root]` fails, and the message names both choices with their source subterms |
| C5 | Done | `dbl`'s argument is shared once (`call5.cmpF`: one `CmpF.letF`); `c5i := ign (… =:= …)`, whose ignored argument is a unification, is generated through `CmpF.letDrop`/`Snd.letDrop` with `Demandless.nzero`: the argument is never translated |
| C6 | Met in substance | `#logic_record call5`: coverage by `call5_covered_gen`; generated: `R`, `cmpF`, `natOnly`, `good`, `typed`, `keyCons`, `legal`, `bbranching`; by hand: `call5_covered_gen` (the route theorem itself, one application), `covered_of_cmpF` (universal), `instFaithfulNNat` (the encoding's instance). Before: 34 by hand. `predQ` the same; `call6`/`call6U` add the generic `answersA_completeF` and `enc_ofVal` through their reading. A `run_meta` guard in `PairGenReg.lean` fails if any query-specific hand item comes back. The letter (zero) would need the record to count a registered route theorem whose arguments are all generated, and the universal lemmas it applies, as not by hand: a B4/Z9 classifier change (§3 P3) |
| C7 | Done | Every generated proof depends on at most `propext` and `Quot.sound`, pinned (also `atomDbl.cmpF`/`.snd` and the four route theorems); `add.toRef_rec` on `Quot.sound` only; `call5.natOnly` on none |
| Refusals at the table's edges | Done | `PairGenTests.lean`: a case whose branch recurs (`caseRec`: "V4 has no `CmpF.case`"); two fixed parameters (`add3Q`); a changing parameter (`shiftQ`, refused by the reader before the pairing); a unification guard inside a fuel-dependent bound term (`eqDbl`); a reader refusal (`mixQM`) |
| Atomicity (H5) | Done | A refused run leaves nothing (`C4H.T` absent, checked by `run_meta`); `#logic_pairing q from src` only checks; an existing name is refused |
| Census | Done | Beyond the four targets, generated with no change: `call3`, `call4`, `loopArg`, `atomArg`, `atomDbl` (a guard inside a fuel-dependent bound term), `call1`, `call2`, `callKonst` (a query with no supply); histograms pinned |

## 2. Design findings

**F1. One translation, two emitters; the halves share the target correspondence, not rules** (Fable's ruling, confirmed). The translation `tgt` (`PairTarget.lean`) is a function of a source term, its environment's target terms and the fuel, over a root table allocated once, outside every binder. It runs once at the top to predict `q.T`; the two emitters (`PairGen.lean`) call it again under the environments the rules give them (`A i`, a step's `p`, `q`) and apply each rule goal-directed: named arguments (`A`, `B`, `X`, `tz`, `st`, roots) from the translation, the rest by unifying the rule's conclusion with the goal. A separate annotated tree was not needed. Deviation from the ruling's wording ("annotated tree"), not its content.

**F2. The soundness emitter has no side goals** beyond `rfl` for variables and an atom's operands (`OpsRel.cons`/`nil` with `rfl` fields). Completeness carries all of H3's obligations: root typing (`rfl`), freshness (`decide` on literal lists), supports (structural), and monotonicity (reference-level).

**F3. Every side goal of the four targets is in Fable's table** (and only the rows the targets and the census exercise are tested; F2 and F3 say nothing about the others). Supports: `Supp` constructors, `Supp.recL`, `Supp.caseL`, `Supp.choice2`, the environment's support (`SuppEnv` projections), `Supp.mono_append`. Monotonicity: `Approx.refl`, hypotheses, `Approx.succ`, `recL_mono_all`; `choice2_mono` is exercised by `chMono` (Codex on PR 147: its `MonoTarget` instance must be synthesized, which the rule applier now does for every rule). `ensure`/`linAtom` was not needed by the four targets; the census's `atomDbl` (a guard inside a fuel-dependent bound term) was the one side goal outside the table. Fable's ruling added `BSupp`, `OpsSupp`, `Supp.ensureL_linAtom` and `ensureL_linAtom_mono` (axiom-free, `PairGenRules`) and their solver rows; a non-linear-atom guard there is refused (`eqDbl`). The hand proof of `atomDbl` collapses the fuel; the generated one doesn't.

**F4. H4's wording.** Monotonicity in the argument comes from the generic `recL_mono_all` (jointly monotone in fuel, scrutinee, zero branch and step), not from transporting `f.L.mono`. The per-recursion lemmas `addR_mono₂`, `addR_refines`, `letCmp_add₂` are not used by any generated proof.

**F5. Recursive callees: `f.toRef_rec` from `f.G`'s equation lemmas, all fields `rfl`.** The ruling derives `z'`/`st'` from the translation of `f`'s open reading; the reader reads a recursive declaration only at its calls (`source% add` refuses), so the generator reads `f.G`'s equations at `zero` and `succ` (`getEqnsFor?`), abstracts the recursive call, and pushes `toRef` through the number constructors. `IsRecP`/`IsRecLP` (`PairGenRules`) put the fixed parameter into the statement (`k b` at a hole), so the generated function's fields are all `rfl` and no congruence lemma per function (`addG_congr`) is needed. Limits: exactly one fixed parameter, no supply; a changing parameter is refused. The prediction and the normal form still meet on the reference side (`recL tz st n ts`), so the two readings agree for `add`.

**F6. One simp per query, one unification.** The normal form unfolds `q.L` and its non-recursive callees (found through `generatedExt`) and rewrites with `f.toRef_rec`, `M.toRef_case`, `toRef_choice2`, `toRef_ensureL` and the round trips. `q.toRef_eq`'s proof is the simp proof; its right side is `q.T n` up to unfolding. Generation of all four queries takes about a second, kernel included; no `decide +kernel`, no heartbeat option.

**F7. Roots stay in the program's terms** (`Supply.site 0 Supply.root`, not `[0]`); `decide` evaluates them on literal lists, the typing side goal (`S p = some (.data .nat)`) is `rfl`.

**F8. The differ** reports the first structural mismatch and the source subterm whose prediction contains it. For `call5M` against `call5`: predicted `.hole (.prog ?p)` (the one shared unknown, already assigned), the program has a second hole `idAt 1`; the source subterm is the second use of `b`. Unassigned roots show as metavariables because the failed unification is rolled back; each is now printed with its allocation path ("`?m.1` is the root allocated at [0], one unknown or choice of the source, shared by every use of its variable").

**F9. `NatOnly` generated too** (`q.natOnly`, by unfolding the context's `.ctxR` tables transitively and splitting), so G4's seventh argument is generated. `predQ_natOnly`, by hand in S5, is replaced; `natOnly_tac` failed on it because it doesn't unfold the callee's table.

**F10. `Demandless`: only `nzero`.** A body other than `nzero` that ignores its variable still translates the bound term; C5's ignored unification would be refused there.

**F11. The `Cmp` mode is exercised by `predQ`'s case** (fuel 1) and by `caseLet` (a `let` at one fuel over a case-bound variable, through `Cmp.letC`, whose support premise is read under the environment's support as `CmpF.letC`'s is; Codex on PR 147). A dropped argument nested in another bound term (`dropIn`) needed the root collection to skip it as the translation does. Codex's second round gave the case the same treatment: `Cmp.caseC` (scrutinee support under the environment's, for a nested case on a predecessor, `caseNest`) and `Cmp.letDrop` (an ignored argument inside a case branch, `caseDrop`). The case table covers only a matcher of the shape `Nat → (Unit → N.L) → (N.L → N.L) → N.L → N.L`: a nested match that Lean compiles into one matcher with three alternatives, or a successor branch that ignores its predecessor, is refused by name (`caseFlat`). A recursion inside a case, or a case whose subtree recurs, is refused (no `CmpF.case`).

**F12. One walk or two.** One translation, two emitters. The soundness emitter covers a wider fragment (no supports, no freshness, no monotonicity), so a query outside completeness's table can still get `q.snd`; today both halves are emitted or neither (atomicity). See §3 P1.

**F13. The cost of the first unsupported form, `CmpF.case`** (a case whose branch recurs, `caseRec`): one rule (the case at every fuel, from the branches' `CmpF`), monotonicity of `caseL` in its branches, and about 12 emitter lines dispatching it like `Cmp.case`. Nothing in the translation changes.

**F14. One family in the evidence, not in the statements.** `paired`, `source` and coverage are all reached from `q.cmpF`/`q.snd`, but as three registered statements with their own route theorems; nothing states that a pairing implies the other two for every query. The coverage route is one application of `covered_of_cmpF`; `source` would be one of a universal `source_of_pairing` (§3 P2).

**F15. The record depends on file layout.** The generated route overrides the hand one because `PairGenReg.lean` is imported later. Option (i) of the ruling (register in place, beside the hand theorem) is impossible: the generator imports the files that hold the hand theorems. The override is pinned by `#logic_record`, so a reordering would be caught, not silent.

**F16. What a theorem for all first-order recursion over numbers would still need.** The translation `tgt` as a Lean function with a correctness theorem (today a `MetaM` program whose outputs are checked); `CmpF.case`; recursion with several fixed or changing parameters (the `IsRecP` form with a vector of parameters, and a monotonicity lemma for it); `Demandless` beyond `nzero`; and unification in the table (out of scope, S6). With those, `∀ q in the fragment, CmpF … ∧ Snd …` would be one theorem about `tgt`, and `#logic_pairing` would become an instance.

**Deferred.** H2's open forms (`Tm Γ` with an environment, for a declaration with parameters).

## 3. Proposals to `doc/DESIGN.md`

- **P1. Emit the halves independently.** `q.snd` whenever soundness's walk succeeds, `q.cmpF` when completeness's does; refuse each by name. Gains `sound` for queries outside completeness's table (F12).
- **P2. A universal `source_of_pairing`**: `CmpF … → (∀ n σ, Coherent σ → Snd …) → source-statement q`, so `source` joins coverage as one application to generated arguments (F14).
- **P3. B4's Z9 classifier**: count a registered route theorem whose arguments are all generated, and the universal lemmas it applies (`covered_of_cmpF`, `instFaithfulNNat`, `answersA_completeF`, `enc_ofVal`), as generated or universal rather than by hand. C6's letter (zero) then holds for `call5`.
- **P4. `CmpF.case` next** (F13): the cheapest extension, and it brings `caseRec`-like queries in.
- **P5. H4's wording**: "monotonicity in the argument comes from the generic `recL_mono_all`", not from `f.L.mono` (F4).
- **P6. H2's open forms stay deferred** until a declaration with parameters is a coverage target.
