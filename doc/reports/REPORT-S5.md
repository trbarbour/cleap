# Report: step S5 (discovery evidence generated; Q26 for a recursive query)

18 December 2026 · brief: `doc/TASK-S5.md` · design: `doc/DESIGN.md` D41, D34, D38, L15, L19, L22, L24, Q20, Q26 · code: `KicsLean/Legal.lean`, `KicsLean/KeyShape.lean` (new), `KicsLean/Derive.lean`, `Cleap/Meta/ParamEvidence.lean`, `Cleap/Meta/Legal.lean`, `Cleap/Meta/Keys.lean` (new), `Cleap/Meta/Connect.lean`, `Goodness.lean`, `MonoTac.lean`, `Typing.lean`, `Types.lean`, `Lift.lean` · tests: `Cleap/Tests/S5Evidence.lean`, `S5Legal.lean`, `S5Keys.lean`, `Cleap/Bridge/S5Call5.lean`, `Cleap/Bridge/S5Guard.lean` · trace: `doc/TRACE.md` §57 · PRs: 135 (S5.0, C1), 137 (S5.1), 138 (S5.2, S5.3), this one (S5.4, S5.5)

**Status: complete, S5.0 to S5.5.** Every criterion and test of the brief is met. Fable ruled four times during the step (S5.0, legality, aliases, key consistency); none escalated.

- Every new theorem depends on at most `propext` and `Quot.sound`; the axioms are pinned. The new KicsLean modules are on the migration list. Audit pins moved with the generator (PRs 135, 137, 138), none in this PR.
- No statement the brief fixes changed. `RootRefs` and `KeysOK` stay as sufficient lemmas (`RootRefs.legal`, `N.L.keyCons_of_guards`); `t6_keysOK` is kept and unused.
- No theorem of this step evaluates a check at a fixed fuel to discharge a premise of derivation. One premise of `t6`'s run theorem still does (`t6_rootOK`, from S4); F4 says why, and that it is not this step's.

> **Q26 holds for a recursive query whose fuel grows with the observation.** For every observation `v` of `call5` (`let b := free; dbl (b + b)`, the multiples of four), with no other hypothesis: from some stage, every round of the reference schedule has a witnessed candidate that holds under a valuation giving `v`, and the stopping run shows one or ends exhaustively with one (`call5_covered`, registered as `call5`'s `covered`). The fuel comes from the pairing; every premise of the derivation is generated and holds at every fuel. Observation `4m` needs fuel above `m` (`call5_fuel_gt`).

## 1. Criteria, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| S5.0 / V1 | Done | `predQ_run` (`Cleap/Tests/S5Evidence.lean`): two candidates, no refusal, exhaustive; the field column `arg 0 (prog [0])` fails `rootOK` |
| S5.0 / C4's term | Done | `c4` (`let x := free; atom!((x <\|> 0) ≤ 2) &> x`): `c4_guards`, `c4_not_keysOK` |
| S5.0 (Fable) | Done | `Types.atRoot` clears section variables (generated declarations under `variable {R …}`); `Cleap/Meta/ParamEvidence.lean` gives typing and the bound for plain definitions with parameters (`small.L.typed`, `small.L.aw`); `predQ` typed and bounded |
| C1 | Done | `RefsLegal`, `no_refusal_legal`, `derivation_of_semA_legal`; `RootRefs.legal`; S4's `no_refusal` and `derivation_of_semA` unchanged, now corollaries (`KicsLean/Derive.lean`) |
| C2 | Done | `LegalS` and `N.L.Legal`/`Bool.L.Legal` (`KicsLean/Legal.lean`); `LegalS.refsLegal` (no `Good` or `Typed` premise); `q.legal` emitted (`Cleap/Meta/Legal.lean`, `#logic_legal`); `predQ.legal`, `predQ_refsLegal`; `predQ.typed` by the walker |
| V3 | Done | `v3_not_legal`, `v3_refused` (`Cleap/Tests/S5Legal.lean`) |
| V4 | Done | `v4_not_legal`, `v4_refused`, and `v4_legal_in_scope` as the control |
| C3 | Done | `t6.keyCons`, `e12.keyCons`, `call5.keyCons`, `predQ.keyCons` at every fuel (`Cleap/Meta/Keys.lean`, `#logic_keys`); `t6_q26` and `e12_constrained` use them; `t6_keysOK` unused |
| C4 | Done | `c4_pathwise`: `KeysOK` false and `c4.keyCons` (`Cleap/Tests/S5Keys.lean`) |
| V2 | Done | `k8_keyCons'` by `keycons [k8]`; K9 refused, naming the key and both payloads (pinned message) |
| C5 | Done | `T.L.instDemandBound` emitted per connected type; both hand instances removed (`T6Run`, `EmptyLog`, and a test's local one); `DemandBound KicsLean.Bool.L` (`Derive.lean`); a Boolean query `bq` gets `keyCons` |
| C6 | Done | `call5_derivation`, `call5_covered` (`Cleap/Bridge/S5Call5.lean`) |
| V5 | Done | `call5_fuel_gt`, `call5_v5`: any derivation of `8` is at fuel `≥ 3`; `0` is served at fuel `1`, where only `0` is a value |
| V7 | Done | `call5M` (the unknown bound inside each copy) answers `2` (`call5M_answers_two`), which `call5` never observes; `call5M_unpaired` |
| C7 | Done | `call6 := (let b := free; atom!(b ≤ 3) &> dbl (b + b)) <\|> 0`; `call6_covered` (`Cleap/Bridge/S5Guard.lean`) |
| V6 | Done | `call6U` (guard `b + 1 ≤ 0`): `call6U_covered` (the plain answer); `call6U_only_zero`: at any index of any schedule, a holding candidate has only `0` as an instance |
| C8 | Done | `predQ_covered`, with `predQ.legal` for the field post |

The coverage theorems of S5.4 and S5.5 are registered as `covered` capabilities (`call5`, `call6`, `predQ`), with `call5` also `certified`. The brief puts registration out of scope; B3 had merged, so registering was free and the records now show which evidence is generated (all of it, for `call5` and `call6`, beyond the pairing).

## 2. Design findings

**F1. Key consistency at sequential composition: regions and a frame, nothing more (A5, D41).** The generated statement is `KeyS σ K U t`: every post on the σ-path is either in the frame `K` (the posts of shared values, with their payloads) or has its key in the region `U` (keys the term allocates itself), and posts in `U` agree.
- **Sequential composition** (`KeyS.seq`): if `t`'s posts lie within `a`'s and `b`'s, and `a`'s region and `b`'s are disjoint (`Disj`), then `t` is consistent in the union. Disjointness is syntactic: regions are supply subtrees (`Region.under s`) and single sites, and distinct sites close by `rfl` (`Disj.sites'`, `Disj.only_only`).
- **Shared computations** (`KeyS.bind`): a value used twice is consistent in every frame that already holds its posts, and the frame is quantified. Its repeated posts are the same key with the same payload, because they are the same Lean value. **Nothing more was needed** than "same key, same payload".
- **Choice** (`KeyS.choice`): each alternative under its selecting decision. This is what admits `c4`, where two alternatives post different payloads under one key.
- **Generated code never produces K9.** Keys come from fresh sites of a supply split per group, so a key repeats on one path only through a shared value. K9 is a hand term; the `keycons` tactic refuses it and names the clash.

**F2. One bundle or three (A1, D41).** Keep three statements, emitted separately and bundled only by the theorem that consumes them (`derivation_of_semA_legal`, `covered_of_cmpF`).
- Each fails for a different reason, and the record should say which. Legality declines `=:=` (F4), key consistency declines function values, and the bound declines pair results (P3).
- Each has its own walk mode with its own side goals (scope lists, regions, alternative counts). A bundle would make every failure opaque.
- A query with one of them still has uses: `t6` uses generated keys with a checked root premise.

**F3. Legality is the reference premise (A2, A3).** `LegalS S Γ t`: a hole needs `InScope` and a number or Boolean type code; a guard needs its atom's references legal (`AtomRefs`) in the current scope. A match narrows the scope, so a field of a matched parent is legal below the match (`predQ`).
- **The bridge needs no `Good` or `Typed` premise** (`LegalS.refsLegal`). Following `bprobe` with `ScopeIn b.map Γ` is enough, given the alias invariant below.
- **Aliases** (Fable's ruling, option b): `NoAssume t` (the probe never meets an `assume`) gives `DInv.noAlias` (the map has no alias), maintained by the derivation. Legality has no bind-guard rule, so `N.L.Legal.noAssume`. That is why legality declines `=:=`.
- **What the walk needs to follow an alias.** A canonical form for references (`canon` through the map), applied both to the admission test and to the scope check. A parent alias locates a decision; it does not make one. So `scopedInB` must be read through `canon`. Fable's two-root counterexample shows the naive rule fails: `x =:= y`, then a post on `y.0`, legal only through `x`'s decision.
- **Finding, report only:** if `Constraint.Scoped` and `ConstraintOK` gave atoms real clauses, `Good ∧ Typed` would imply `RefsLegal`, and the third statement would fold into the first two.

**F4. `t6` keeps a fuel-0 root check (A9, A10).** `t6` unifies (`x =:= succ y`), so legality declines it (F3), and its root premise stays the S4 check `t6_rootOK`, evaluated at fuel 0. This is sound only because `t6`'s meaning does not depend on fuel. The step's acceptance criterion holds for its own theorems; `t6`'s is S4's. Lifting it needs the alias rule of F3.

**F5. What `call5` needed that a general theorem for first-order recursion over numbers also needs (Q26).**
1. **Completeness with the fuel chosen after the derivation** (`CmpF`, with `CmpF.letF` for the bound recursion). This is the only hand part. S5.5 adds `CmpF.choice`, `CmpF.atom` and `Cmp.letVar`, so these shapes are now covered by rules. A tactic walking the source term against the lifted term would generate it; this is the next missing piece.
2. **Every derivation premise at every fuel**: goodness, typing, legality, key consistency (all generated) and `DemandBound` (emitted).
3. **The branching bound at every fuel** (generated, 2).
4. **Nothing else.** The route is one lemma (`covered_of_cmpF`): completeness plus the five generated families give `Covered` for every observation.
- **Soundness of the pairing is not needed for coverage.** Only V6 and V7 use it, to exclude answers.

**F6. The fuel depends on the observation, and that is now a theorem (V5).** `call5_fuel_gt`: any run of `call5` with value `w` at fuel `n` has `w = 4m` with `m < n`. The proof reads the source derivation of the body (`addV_snd`) and the recursion's narrowing (`addR_hole_total`). So no single fuel serves every observation, and a theorem that fixed one could not hold.

**F7. A match site that calls an atom helper (typing walker).** Typing failed at `predQ`'s match site for two reasons:
- the helper `small` has a parameter, and the evidence emitters handled only queries and match units (fixed by `ParamEvidence`);
- the match site needed the scrutinee's typing as a fallback hypothesis (`typedGroup`).
- **Walker lessons.** A predicate the walker meets must be a structure, not a definition that unfolds to `∀`: the walker telescopes definitions, and the lemma keys break (`AtomRefs`, `KeyS`, `Disj`, `Region.Sub`). A goal of type `Region` (a function type) must not be introduced. Congruence lemmas at a match site need the scrutinee's instances as plain implicits.

**F8. A8 was not needed (D38).** Generated code gets argument monotonicity from `f.L.mono`; `recL_mono_arg` with `StepMono` stayed a hand lemma for the reference recursion only.

**F9. A demanded guard beside a plain alternative (C7, V6).** The constrained answers of `call6` carry their guard in the log and are witnessed through the store; the plain `0` has an empty log (T11). With the guard unsatisfiable, the plain answer is still covered, and every candidate that holds has value `0`. The search's soundness gives this directly; no table of rounds is needed.

## 3. Proposals to `doc/DESIGN.md`

- **D41:** state the three discovery statements (legality, pathwise key consistency, demand bound) as generated beside `Good` and `Typed`, unbundled (F2). Pathwise key consistency is `KeyS` with frame and regions (F1).
- **D41, aliases:** the next step for legality is references read through `canon`, scope included (F3). Until then, queries that unify keep a checked root premise (F4).
- **Q26:** the general route is `covered_of_cmpF` (F5). What is missing for a general theorem over first-order numeric recursion is generated completeness (`CmpF`) for the lifted term.
- **D39:** consider giving atoms real clauses in `Constraint.Scoped` and `ConstraintOK`, so legality follows from goodness and typing (F3).
- **Q20:** no change. Every query here has bound 2.
