# Traceability: requirements → decisions → verification

Draft, Dec 13, 2026. Sources: `doc/DESIGN.md` (requirements L1–L12, decisions D1–D27, open questions Q1–Q11, prototype steps 1–7) and `doc/TASK.md` (milestone decisions B1–B15, theorems Th1–Th5, tests T1–T8, measurements M1–M2, acceptance checks).

Verification items used below:

| Id | Item | Source |
| --- | --- | --- |
| Th1 | Search soundness per round: every `(v, D)` from `searchAt n P` has `eval D (P n s₀) = value v` | TASK step 2, theorem 1 |
| Th2 | Search soundness across rounds: every answer of `search k P` is in `answers P` | TASK step 2, theorem 2 |
| Th3 | `eval` is monotone in the approximation order `⊑` (`cut` below everything) | TASK step 2, theorem 3 |
| Th4 | Fuel monotonicity: `n ≤ m → f n x ⊑ f m x` (required for `add`, `double`; stated for the rest) | TASK step 2, theorem 4 |
| Th5 | Per-round exhaustiveness: flag `exhaustive` ⇒ every value of `eval D (P n s₀)` is reported. **Optional** ("if time allows") | TASK step 2, theorem 5 |
| C1 | `lake build` succeeds with no `sorry` | TASK acceptance |
| C2 | `grep`: no `partial`, `unsafe`, `implemented_by`, `partial_fixpoint`, `@[extern]` | TASK acceptance |
| C3 | Every lifted definition structural (no `termination_by` / `decreasing_by`), `#print axioms` empty | TASK step 1 and acceptance |
| C4 | Theorem axioms limited to `propext`, `Quot.sound`, `Classical.choice` | TASK acceptance |
| T1–T8 | Regression and coverage tests, as `#guard` in `Tests.lean` | TASK tests |
| M1 | Round growth under iterative deepening (Q2) | TASK measurements |
| M2 | `Unit → T` versus `Thunk T` for suspended children (Q6) | TASK measurements |

Coverage levels: **Full** means the milestone verifies the requirement as far as it applies to hand-lifted first-order code; **Partial** means some clauses are verified; **None** means nothing in the milestone verifies it; **Later** names the prototype step whose plan covers it; **Gap** means no planned step names a test or theorem for it.

## 1. Requirements L1–L12

| Req | Decisions serving it | Milestone B-items | Verified in milestone by | Coverage | Later / gaps |
| --- | --- | --- | --- | --- | --- |
| L1 Conservative | D6, D7 | — | — | **None** | Step 3 (scoped `<\|>`, skeletons). **G1:** no planned test that existing programs keep syntax, typing, meaning *and performance*; DESIGN only reports `<\|>` scoping as "tested" during review. |
| L2 Minimal | D1, D7, D10, D24 | B6, B8 | Choice: T1, T2, T7. Logic variables: T3–T6. Unification: T4–T6. Failure: only through a disagreeing `bind` (T4–T6). | **Partial** | Encapsulated search: step 7 (D24). **G2:** no test uses an explicit `fail` node. Minimality itself is a review criterion, not testable. |
| L3 Totality kept | D3, D4, D11, D20 | B1, B9, B14 | C2, C3; fuel `cut` behaviour T3, T4 | **Full** (for hand-written code) | Generated code: step 3 must re-run C2/C3 on generated declarations. Tier 2 (D20): step 4. |
| L4 Declarative meaning | D6, D12, D13, D14, D16, D18, D19, D22, D23, D24, D27 | B10–B13, B15 | Soundness: Th1, Th2. Union over fuel justified by Th3 + Th4 (add, double only). Once-only reporting: T8. Flag: T1–T8. | **Partial** | Adequacy theorems (D22): step 3. Undecided label: step 5. **G3:** "complete in the limit" has no planned theorem in any step; Th5 (per-round exhaustiveness) is optional. **G4:** Th4 only required for `add`, `double`; `half`, `isZeroSum`, `not`, `unify` may be left unproved. |
| L5 Call-time choice | D1, D11, D24, D27 | B3 | T1 (`double coin` → 0, 2) against T2 (`add coin coin` → 0, 1, 1, 2) | **Full** (first-order) | Supply at application (D27): out of scope here; no step of the prototype plan names it. **G5:** no planned test of the `let f := fun _ => coin; f () + f ()` example. Capsules (D24): step 7. |
| L6 Demand-driven branching | D1, D2, D10 | B5, B9 | Pull-tabbing: T7. Narrowing a hole when inspected: T3–T6. | **Partial** | **G6:** no test that an *uninspected* choice or failure does not branch, e.g. a lifted `const zero coin` giving one answer, or `const zero fail` giving 0 (DESIGN "Strict evaluation doesn't change the meaning"). |
| L7 Search independent of evaluation | D25 | B14 (BFS only) | — | **None** | DFS, iterative deepening, parallel: step 7. **G7:** no planned test that all strategies yield the same answer multiset on the same tree. Parallel against breadth-first: proved in step C4 (`parSearchAt_agrees`, §26). |
| L8 Reuse of Lean definitions | D8, D9, D20, D21 | — | — | **None** (out of scope) | Step 4 (`Nat.gcd`, division, tier 1). No named tests yet. |
| L9 Kernel-checked | D3, D5, D13, D14, D17, D18 | — | C2, C3, C4 | **Full** (for hand-written code) | Generated output (D5): step 3. Checker soundness (D14): step 5. |
| L10 Cost | D4, D9, D11 | B1 | M1, M2 (measured only) | **Partial** | **G8:** no acceptance threshold, and nothing compares lifted deterministic code with plain Lean speed. Determinism analysis (D11): no step names it. Q9: step 5. |
| L11 Types and proofs deterministic | D21, D26 | — | — | **None** | Steps 3–4. **G9:** no planned test that a logic value cannot reach a type index or proof (tier 3 rejection messages). |
| L12 Extensible constraint domains | D9, D13, D15, D16, D17, D19 | B6 (`atom` stub only) | — | **None** (out of scope) | Step 5 ("each theory added only through `Theory`"); step 6 (CHR). |

## 2. Milestone decisions B1–B15

| B | Refines | Verified by | Notes |
| --- | --- | --- | --- |
| B1 `Susp := Unit → α` | D4, Q6 | C3 (structural through `l ()`), M2 | |
| B2 `Path := List Nat`, `prog` namespace only | D11 | T2, T3 | Solver namespace and cached hash deferred. |
| B3 Supply split discipline | D11, L5 | T1, T2, T3 | |
| B4 Variable owns ID subtree | D11 | T3 (ID-collision regression), T4 | |
| B5 Binary decisions, hole narrows to `choice` with its own ID | D10, L6 | T3–T6 | Types with more than two constructors deferred; no planned test. |
| B6 `Constraint := bind \| atom` stub | D10, D13 | T4–T6 | Disagreeing `bind` fails the branch: exercised implicitly in T4–T6, no dedicated test. |
| B7 Guard asserted once per path | DESIGN "Guards carry IDs" | — | **G10:** untested. With `bind`-only constraints a repeated assertion is idempotent, so the behaviour is invisible in answers; it could be checked by counting assertions, or a test where pull-tabbing copies a guard (e.g. `double` of a guarded value). |
| B8 `=:=` spine-first; hole–hole is `alias`; the unifier does no occurs check, `addBinds` does (for every type) | D10 | T4, T5b, T6; U8 (`KicsLean/Tests.lean`) | **G11:** no test unifies two holes, so `alias` is never exercised. |
| B9 Fuel 0 expands a hole once into `cut` children | D3 | T3, T4 thresholds | |
| B10 `DecisionMap` as association list | (proof convenience) | Th1 | |
| B11 `Outcome := value \| fail \| cut \| need` | DESIGN "The denotation" | Th1, Th3 | |
| B12 Normalised answers; partial `_p` allowed; `cut` answers dropped; multiset | D23, L4 | T2, T3 (duplicates), T3/T4 (cut answers dropped) | **G12:** no test produces a partial answer containing an undecided hole `_p`. |
| B13 `searchAt` and rounds 1, 2, 4, … with dedup by path | D23 | T8, Th2 | |
| B14 BFS structural on a node budget; exhausted budget ⇒ `cut` | L3, L7 | — | **G13:** no test exhausts the node budget. |
| B15 Flag `exhaustive \| cut` (`undecided` unreachable) | D12 | T1–T8; Th5 (optional) | |

## 3. Tests and theorems → what they verify (reverse view)

| Item | Requirements | Decisions | B-items |
| --- | --- | --- | --- |
| T1 `double coin` | L5, L6 | D1, D11, D12 | B3, B12, B15 |
| T2 `add coin coin` | L5 | D11 | B2, B3, B12 |
| T3 `add free coin` at 3 | L3, L6 | D3, D11, D12 | B2–B5, B9, B12 |
| T4 `x + x =:= 4` | L2, L4, L6 | D3, D10, D12 | B4–B9, B12 |
| T5 `half` | L6 | D3 (flattening) | B5, B8, B9 |
| T6 `isZeroSum` | L6 | D3 (fuel-indexed matcher) | B5, B8 |
| T7 `not (choice …)` | L6 | D1 | B5 |
| T8 `search 8` on T3 | L4 | D23 | B13 |
| Th1, Th2 | L4 | D12, D23 (and D14 in miniature) | B10, B11, B13 |
| Th3, Th4 | L4 | D3, D22 (monotonicity half) | B9, B11 |
| Th5 | L4 | D12 | B15 |
| C1–C4 | L3, L9 | D3, D5 | B1 |
| M1 | L10 | D3 (Q2) | B13 |
| M2 | L10 | D4 (Q6) | B1 |

## 4. Decisions D1–D27 in the milestone

| D | Serves | Milestone | Verified by / deferred to |
| --- | --- | --- | --- |
| D1 Pull-tabbing | L2, L5, L6 | Yes | T1, T2, T7 |
| D2 Lifted type per inductive | L6 | By hand | Compiles (C1); generation in step 3 |
| D3 Fuel recursion, matchers, flattening | L3, L9 | Yes | C3, T5, T6, M1 |
| D4 Strict + `Susp` | L3, L10 | Yes | C3, M2 |
| D5 Elaborator / `MetaM` only | L9 | No | Step 3 |
| D6 Skeletons | L1, L4 | No | Step 3 |
| D7 Scoped `<\|>` | L1, L2 | No | Step 3 (see G1) |
| D8 Case-tree lifting | L8 | No | Step 3 |
| D9 Native numbers / theory terms | L8, L10, L12 | No | Step 5 |
| D10 `=:=` binds IDs | L2, L6 | Yes (no numbers) | T4–T6; G11 |
| D11 IDs and supply | L3, L5, L10 | Partly (no hash, no solver namespace, no determinism analysis) | T1–T4 |
| D12 Three-valued flag | L4 | Two values | T1–T8, Th5 |
| D13 Checked steps | L4, L9, L12 | `bind` only | Step 5 |
| D14 One soundness theorem over `checkStep` | L4, L9 | Analogue for `bind` | Th1; full form step 5 |
| D15 Initial theories | L12 | No | Step 5 |
| D16 Nonlinear narrowing, ℕ subtraction/division | L4, L12 | No | Step 5 |
| D17 CHR engine | L9, L12 | No | Step 6 |
| D18 No meta-logical primitives | L4, L9 | Trivially (none written) | Step 6 |
| D19 Guards only steer | L4, L12 | No | Step 6 |
| D20 Tier 2 / tier 3 | L3, L8 | No | Step 4 |
| D21 Proof-carrying types | L8, L11 | No | Step 4 |
| D22 Adequacy + monotonicity | L4 | Monotonicity only | Th3, Th4; adequacy step 3 |
| D23 Report once | L4 | Yes | T8, Th2 |
| D24 Set functions | L2, L4, L5 | No | Step 7 |
| D25 Parallel search | L7 | First slice (step C4, §26): one fork level, pure model and tasks | Recursive forking, work stealing, first-answer `IO` API |
| D26 `free` at indexed types | L11 | No | No step names it (Q1) |
| D27 Supply at application | L4, L5 | No (out of scope, though TASK lists it as relevant) | No step names it (G5) |

## 5. Gaps and inconsistencies

Gaps (no planned test or theorem):

- **G1** L1: no test of conservativity, including unchanged performance of ordinary Lean code.
- **G2** L2: explicit `fail` never appears in a test.
- **G3** L4: completeness in the limit has no theorem anywhere; per-round exhaustiveness (Th5) is optional.
- **G4** L4: fuel monotonicity required only for `add` and `double`.
- **G5** L5/D27: supply-at-application and the `f () + f ()` example are in no prototype step.
- **G6** L6: no test that an uninspected choice or failure does not branch.
- **G7** L7: no test that strategies agree.
- **G8** L10: no threshold and no comparison with plain Lean; the determinism analysis is in no step.
- **G9** L11: no test that tier 3 rejects logic values in types or proofs.
- **G10** B7: once-per-path guard assertion untested.
- **G11** B8: hole–hole `alias` untested.
- **G12** B12: partial answers with `_p` untested.
- **G13** B14: node-budget exhaustion untested.
- D26 and D27 are assigned to no prototype step.

Cheap additions for this milestone, if wanted (G2, G6, G10–G13): `const zero coin` → 0 exhaustive; `const zero fail` → 0; `let x := free; let y := free; guard (x =:= y); guard (x =:= 1); y` → 1 (alias); `let x := free; guard (isZeroSum x x =:= false); x` at low fuel → a partial answer `succ _p`; a query with a node budget of 1 → flag `cut`.

Inconsistencies in TASK.md that affect tracing:

- "four regression tests" in the goal, but eight tests T1–T8.
- T4 and T5 each name several rows or queries under one id; sub-ids (T4a–c, T5a–b) would make results traceable.
- D27 is listed among the relevant decisions but is out of scope.
- `DESIGN.md` is said to be in the repository root; it is in `doc/`.

## 6. Step 2b (TASK-2.md): decisions C1–C7 → verification

Added with step 2b. New verification items: theorem E (search side proved; full statement `TheoremE` stated over built maps), A (`add_adequate`, `not_adequate`), U (stated as `Reference.UnifySpec`, tested by U11), tests U1–U11, P1–P3, L1–L3, the C4 and C5 tests in `Tests.lean`, and measurement M3. Details and evidence: `doc/reports/REPORT-2.md`.

| Decision | Serves | Verified by |
| --- | --- | --- |
| C1 Arity in `ctor` decisions | L4 (D10) | U2 (narrowed variable merged with a bound one); U11 merge family; arities carried on `choice` (REPORT-2 finding 1) |
| C2 Aliasing two decided variables | L2, L4 (D10) | U1, U2, U5, U6, U10; U11 (≈ 3,300 systematic merges plus sampled sequences) |
| C3 Occurs check | L3, L4 (D10) | U7, U8, U9 (rejected by `addBinds` itself, not by `resolve` fuel); U11 |
| C4 Three flags | L4 (D12) | C4 tests (both cuts at once); R1 flag translation of T1–T8 |
| C5 Early stop for refining programs | L4 (D12, D23) | `Refining.searchAt_stable`, `Refining.search_eq`; early-stop test on T4; M3 |
| C6 Answers unchanged | L4 (D23) | T8, U3, U4 (open answers) |
| C7 Lifted pairs | L5 (D1) | P1–P3, pair `=:=` test |

Gaps closed: **G2** (explicit `fail`: L1, L3), **G3** in part (search side of exhaustiveness), **G4** (monotonicity proved for every function, as before), **G6** (L1, L2: an uninspected failure or variable does not branch), **G11** (U3, U4), **G12** (U3, U4, X4), **G13** (C4 tests). Still open: completeness of one exhaustive round (the rest of theorem E) and theorem U.

## 7. Step T2 (TASK-T2.md): the tier 2 rigid lift → verification

Added with step T2. Modules `KicsLean/Rigid.lean` (definitions), `KicsLean/RigidProofs.lean` (A1–A6) and `KicsLean/RigidTests.lean` (K1–K10). Details and evidence: `doc/reports/REPORT-T2.md`.

| Item | Serves | Verified by |
| --- | --- | --- |
| R1 `Known` (make known, CPS, fuel pattern) | L8, L3 (D20) | Structural (audit R6), axiom-free (audit R8 now covers `KicsLean.Rigid`); A1–A5 per argument type as `KnownLaws` fields for `N.L`, `Bool.L` |
| R2 `Embed` | L8 (D20) | A1 (`rigid1_embed`, …), `EmbedLaws` for `N.L`, `Bool.L` |
| R3 `rigid1`, `rigid2`, `rigid3` | L8 (D20) | A1–A5; K1, K2, K8, K10, `rigid3` test |
| R4 Proof arguments from `Decidable`; false obligation is `fail` | L8, L11 (D20, D21) | `rigidDec_embed_neg`, `rigidDec_complete`; K4, K6, `Nat.sub` tests |
| R5 Fuel is the caller's level | L3 (D3) | K10 (mixing tiers), K7 thresholds |
| R6 Tier 2 is strict | L6, L8 (D20) | K5, K6, K7 against tier 1 `ignore`, `first`; A6 |
| A1 Adequacy | L4 (D22) | `rigid1_embed`, `rigid2_embed`, `rigidDec_embed_pos/neg`, `rigidDec2_embed_pos/neg` |
| A2 Argument-monotone | L4 (D22) | `rigid1_mono`, `rigid2_mono`, `rigidDec_mono`, `rigidDec2_mono` |
| A3 Goodness, scoping | L4 (D22, G9, G10) | `rigid1_good`, `rigid2_good`, `rigidDec_good`, `rigid1_scoped`, `rigid2_scoped`, `rigidDec_scoped` |
| A4 Soundness under a valuation | L4 | `rigid1_sound`, `rigid2_sound`, `rigidDec_sound`, `rigidDec2_sound` |
| A5 Completeness under a valuation | L4 | `rigid1_complete`, `rigid2_complete`, `rigidDec_complete`, `rigidDec2_complete` |
| A6 Subset of tier 1 | L8 (D20) | `ignore_subset`, `first_subset`; general form `rigid1_subset`, under tier 1 completeness as hypothesis |
| K9 Pull-tabbing keeps IDs | L5 (D1) | `rfl` examples in `RigidTests.lean` |

Coverage change: **L8** moves from None to Partial (tier 2 by hand for `N.L`, `Bool.L`, `Color.L`, lists and pairs; generation is step 3i; `Fin`, subtypes and structures with Prop fields are not covered). **D20** is verified for the combinator; the tier declaration and the elaborator default are step 3i. **D21** only for `Decidable` preconditions of function arguments.

## 8. Step 2d (TASK-2d.md): decisions H1–H6 → verification

Added with step 2d. All the theorems listed are proved, with axioms at most `propext`, `Quot.sound` and `Classical.choice`. Details and evidence: `doc/reports/REPORT-2d.md`.

| Decision | Serves | Verified by |
| --- | --- | --- |
| H1 Binding-list test result | L4 (D10, D22) | `bindingTest`, `bindOKB_sound`, `bindingTestFrom_success`, `bindingTestFrom_inconsistent` (Unification.lean); tests B1 (U11 families, never `illScoped`), B2 (W4 and U12 negatives, `illScoped` at the right position), B3 (`inconsistent` at 1) |
| H2 Meaning of G9 for a unifier | L4 (D22) | G1 `N.L.unify_good`, G2 `Bool.L.unify_good` (Goodness.lean), through `unifyK_good` generalised over accumulated bindings (`BindsOK`) and continuation (`KOK`) |
| H3 Goodness of lifted functions | L4 (D22) | P1: `not.L_good`, `add.L_good`, `double.L_good`, `half.L_good`, `isZeroSum.L_good`, `ensure.L_goodN`, `ensure.L_goodB`, plus the primitives `coin`, `free`, `ofNat` (Goodness.lean) |
| H4 Public search needs a refining program | L4 (D12, D23) | `Refining.search` is the only multi-round search; `searchAllRounds` kept and documented as unsound for deduplication; `Refining.search_eq`; test R2 (pins why) |
| H5 E for the accumulated list | L4 (D23) | D1 `sameAs_lookup`, D2 `N.L.eval_sameAs`/`Bool.L.eval_sameAs`, D3 `probe_of_eval`, D4 `suppressed_covers`, E2 `Refining.search_complete` (Accumulated.lean) |
| H6 Differential tests | L4 (D10) | R1 (≥ 800 well-scoped cases against the valuation oracle, Tests.lean) |

| Theorem | Statement | Where |
| --- | --- | --- |
| M1 | `mergeSpec : MergeSpec` | Unification.lean |
| M2 | W1, U1, U2 for binding lists with no `MergeSpec` hypothesis | `addBinds_spec`, `addBinds_some_iff`, `addBinds_sat_iff`, `addBinds_wellScoped` |
| P2 | `Good` at every fuel for T1–T7 and U1–U9 | GoodPrograms.lean (`T1_good` … `U9b_good`) |
| C2 | C1, W3, S3, E with no `MergeSpec` hypothesis, `Good` discharged | `Completes` instances (Completeness.lean); `GoodProgram`, `T4_complete`, `guardedDouble_search_complete`, `guardedAdd_search_complete` (GoodPrograms.lean) |

Test B4 checks merges (a failure at depth 2, a success that aliases nested argument holes) against an oracle.

Gaps closed: the **MergeSpec** hypothesis of step 2c; **G9** for unifiers (previously only tested); E for the deduplicated multi-round result (**G3** in full for refining programs). Still open: see `doc/reports/REPORT-2d.md`, section 5 ("Recommendations for step 3i").

## 9. Step 3y (TASK-3y.md): sharing, surface and names → verification

Added with step 3y (the `Cleap` library). New verification items: tests Y1.1–Y1.12, S1–S5, the Y3 name cases, the Y4 shapes and the Y5 regressions, all as `#guard_msgs` or `#guard` in `Cleap/Tests/`, so `lake build` runs them; the generated-declaration audit pinned at 285; the import-only comparison C6. Details and evidence: `doc/reports/REPORT-3y.md`.

| Requirement or decision | Verified by |
| --- | --- |
| L1 conservative extension: no reserved word, other declarations unchanged | S1, S2 and the fall-through tests in `Cleap/Tests/Surface.lean`; S3 by `CleapCompat/With.lean` and `Without.lean`, compared by C6 |
| L3, L9 structural and kernel-checked, no axioms | `#audit_generated` in `Cleap/Tests/Audit.lean` (C5), its self-test `Cleap/Tests/AuditSelfTest.lean`; `lake test` covers `Cleap.Prelude` (C3) |
| L4, L5, D27 sharing and call-time choice | Y1.1–Y1.12 (`Cleap/Tests/Sharing.lean`); Q16 (`Cleap/Tests/Q16.lean`); `tw`, `tw2` (`Cleap/Tests/Shapes.lean`) |
| L8, D8, D20 existing definitions and tiers | `Cleap/Tests/RegressCore.lean`; tier tests and S4 in `Cleap/Tests/Surface.lean` |
| D2 lifted types, n-ary node, `narrow` | `Cleap/Tests/RegressTypes.lean`; `deriving Lifted` in `Cleap/Tests/Basic.lean` |
| D3 fuel, matchers, flattening, suspended siblings | Y4 (`half`, `mixed`, `mixedScrut`, `unzip`) in `Cleap/Tests/Shapes.lean`, accepted by the kernel as structural and audited by C5 |
| D6 skeletons, stubs, no public plain declaration | Y3 cases in `Cleap/Tests/Names.lean` (definitions in `NamesDefs.lean`); stub cost by `scripts/stub-cost.sh` (REPORT-3y section 3) |
| D7 scoped choice | S2 in `Cleap/Tests/Surface.lean` |
| D11 supply sites | `coin`, `twoCoins` in `Cleap/Tests/RegressFuns.lean` |
| Review regressions R1–R11 (D3, D6, D11, D27) | `Cleap/Tests/Review.lean` |
| X3/X4 regression (Y5) | `Cleap/Tests/RegressTypes.lean`, `RegressFuns.lean`, `RegressCore.lean` |

Gaps closed: **G1** in part (S3: an ordinary module is unchanged by `import Cleap`; performance not measured), **G5** (D27: supply at application, `f () + f ()` as Y1.10). Still open from this step: named patterns `m@p` (an `Eq` discriminant) are rejected with a message; see REPORT-3y section 5.

## 10. Review of steps 3y, 2d and T2 (REVIEW-3Y-2D-T2.md) → verification

Follow-up work items from `doc/REVIEW-3Y-2D-T2.md`, section 7. Each row names the review's requirement and what now verifies it.

| Requirement (review section) | Decision | Verified by |
| --- | --- | --- |
| §2, §7 priority 1: a point-free alias or forwarding function keeps the callee's application boundaries | D27 | B1–B5 in `Cleap/Tests/Boundaries.lean` (top-level alias, alias of an alias, forwarding function, whole-group call as body; recorded group arities pinned); implemented by `etaBound` in `Cleap/Meta/Lift.lean` |
| §4.2, §7 priority 3: `=:=` succeeds exactly when its Peano or Boolean operands are equal (self-unification, clashes, aliases, cycles, shared choices; failure, guards and cuts treated separately) | D10, D22 | `N.L.unify_values`, `unify_true_iff`, `unify_ne_false`, `unify_cut`, `unify_sem`, `unify_self`, `unify_cycle`, `unify_alias`, `unify_hole_succ`, `unify_shared_choice`, `selfUnify_illTyped`, and the `Bool.L` versions (`KicsLean/Equality.lean`); differential tests over generated operand pairs in both orders (`KicsLean/EqualityTests.lean`, §4.3) |
| §3, §7 priority 6 (part): `free` only at types whose every narrowing branch has a ground instance; no free function reached through a container | Q15, D27 | A1–A4 in `Cleap/Tests/Admissible.lean` (`List Empty`, `List (Bool → Bool)`, recursive-only type, type variable, function in a product rejected; Peano, lists, pairs, trees accepted; deterministic lists of functions unaffected); implemented by `checkAdmissible` in `Cleap/Meta/Admissible.lean` |
| REVIEW-19-22 §3, §4.3, §5.2, §6: indexed families rejected by the `free` check; partly supplied first groups; exact demand of `=:=` on cut operands; Boolean family size pinned; DESIGN status reconciled | D26, D27, D10, Q15 | `OnlyTrue` and 64/65-type bound cases in `Cleap/Tests/Admissible.lean`; B6, B7 in `Cleap/Tests/Boundaries.lean`; exact-demand guards in `KicsLean/EqualityTests.lean`; `doc/DESIGN.md` Meaning, unification specification and prototype plan |

## 11. Step 3i (TASK-3i.md): integration → verification

One row per part, added as each part merges.

| Item (TASK-3i) | Requirements and decisions | Verified by |
| --- | --- | --- |
| I0: soundness of the reported list (W3, S2, S3) and exactness of an exhaustive search | L4, D12, D23 | `Refining.search_mem`, `search_wellScoped`, `search_answers`, `search_has_instance`, `search_exact` (`KicsLean/SearchSound.lean`) |
| I0, J2 (shape law for `sem`), J3: valuation adequacy of `add`, `ensure`, `=:=` and `narrow`, fuel bounded by `need` | Q12, L4 | `add.L_sound`, `add.L_complete`, `ensure.L_sound`, `ensure.L_complete`, `unify_sound`, `unify_complete`, `N.L.narrow_complete`, `Bool.L.narrow_complete` (`KicsLean/SemLemmas.lean`) |
| I0, J1: instances and the denotation carried across a reference isomorphism | L8, D2, D6 | `RefIso`, `ValIso`, `Transport.lawfulProbe`, `Transport.answers_iff` (`KicsLean/Transport.lean`); `copyAdd_answers` |
| I0, T1, T3, T4 on the hand-written reference `guardedAdd` | L4, D12, D23 | `refAdd_answers` (answers are exactly `{0, 1, 2}`), `refAdd_search` (8 rounds exhaustive; covered values = answers), `refAdd_search_result` (`decide +kernel`) in `KicsLean/ReferenceMilestone.lean` |
| I1, J1: a generated type of reference shape (Peano, two constants) gets every runtime instance by transport; `sem` decodes into the user's type; the generated `narrow` is the reference's | L8, D2, D6 | `Cleap/Meta/Connect.lean` (`toRef`/`ofRef`/`toVal`/`ofVal`, round trips, `refIso`, `valIso`, seven instances, `narrow_eq`, `toRef_narrow`); C1–C4 in `Cleap/Tests/Connect.lean` (connected and unconnected types, instance resolution, decoding, real `searchAt` on generated `add`) |
| I1, J7 (first half): generated theorems and bundles audited with the permitted axioms only | L9, D22 | rule P in `Cleap/Meta/Audit.lean`; pinned counts in `Cleap/Tests/Audit.lean`; `#audit_proofs` self-test |
| I2: `a =:= b` and `b &> x` in logic definitions (scoped syntax, active only while a `@[logic]` declaration is parsed: `logicDecl`; Tim's decision 2026-12-15); `=:=` needs a connected operand type; a query is a parameterless `@[logic] def` whose lift is a `Program` | D10, D6 | placeholders `Logic.unify`, `Logic.ensure` (`Cleap/Placeholders.lean`), scoped syntax and the `logicDecl` command parser (`Cleap/Meta/Surface.lean`), lifting in `Cleap/Meta/Lift.lean`; Q1–Q5 in `Cleap/Tests/Constraints.lean` (milestone query searched to `{0, 1, 2}`, also by `decide +kernel`; `q_eq` against the hand-composed form; precedence; rejection at `List N`; Booleans; Q6 no tokens outside, adjacent `=` `:=` user syntax); collisions with another library's global `=:=`/`&>` in `Cleap/Tests/Operators.lean` |
| I3, J2: every generated function in scope is proved monotone in fuel and arguments (group units by induction on the scrutinee's native `Approx`, fuel wrappers by induction on fuel); a query gets a `Refining` bundle | L3, L9, D22, C5 | `Cleap/Meta/Evidence.lean` (`u.G_mono_all`, `u.G.mono`, `u.L_mono_all`, `u.L.mono`, `f.R`), native `T.L.Approx` and the order lemmas in `Cleap/Meta/Connect.lean`, `KicsLean/MonoGeneric.lean`, `Cleap/PreludeProofs.lean`; V1–V4 in `Cleap/Tests/Evidence.lean` (`q.R` searched to `{0, 1, 2}` by `decide +kernel`; `half`, `isEven`/`isOdd`; out-of-scope groups) |
| I4, J3, T6, T8: the generated `add` means the source `add` under a coherent valuation (fuel-bounded, sound and complete), for a plain `def` lifted by `attribute [logic_narrowing]` and for a `@[logic] def` against its skeleton; translation validation of the generated `add.L` against `KicsLean.add.L` | Q12, L4, D6 | `Cleap/Tests/Correspondence.lean`: `toRef_add`, `toRef_addP` (T8), generic `sound_of_toRef`/`complete_of_toRef` from `KicsLean/SemLemmas.lean` through `sem_eq` (transport), `add.L_sound`/`add.L_complete`, `addP.L_sound`/`addP.L_complete` (T6), `addS_eq_addP`; axioms pinned |
| I5, T1–T5: the milestone on generated code: `sumTwo := (add x y =:= two) &> x`, searched by `sumTwo.R.search 8`, has exactly the answers `0`, `1`, `2` (denotation, budget, exactness, no empty answers, negative controls and mutant `add x x` with `{1}`) | L1, L4, L9, D10, D22, D23 | `Cleap/Tests/Milestone.lean` (`toRef_sumTwo`, `sumTwo_good`, `search_result`, `answers_iff`, `search_exact`, `search_has_instance`, `search2_result`, `two_not_covered2`, `searchM_exact`; axioms pinned); `NonDetHom` in `KicsLean/MonoGeneric.lean` |
| I6: the sharing regressions Y1.1–Y1.12 and B1–B7 give the same answer multisets under the verified `searchAt` as under the test enumerator, with exhaustive flags | D27, L9, D22 | generated probe-only `Normalize` for unconnected types (`T.L.resolve`, `T.L.probe`, audited axiom-free; no laws) in `Cleap/Meta/Connect.lean`; `Cleap/Tests/SearchDiff.lean` (24 programs, plus controls: a non-exhaustive search and a wrong expectation are rejected); `#logic_connection` reports the probe |
| I7, J5: a call of a function with no lift is an inline `KicsLean.rigid1/2/3` (arguments let-bound once; implicit and instance arguments left to elaboration only when re-elaborating the callee reproduces them, `rebuiltMismatch`, else refused; a missing argument gives a function value); `Known` by transport and `Embed` = the generated `T.L.embed` (`embed_toRef` links it to the reference); refusals for proof arguments, more than 3 value arguments, unconnected types, literals | D20, R3, K5, K7, K8, K9, K10 | `liftRigid` in `Cleap/Meta/Lift.lean`; `instKnown`, `instEmbed`, `embed_toRef` in `Cleap/Meta/Connect.lean`; audit boundary `rigidCalleeExt`; `Cleap/Tests/Rigid.lean` RK1–RK7 (gcd on known arguments, `let x := coin; mul x x`, rigid vs tier 1 flags per fuel, closure and aliases, tier 1 on a rigid result, refusals, a non-default instance and an undetermined implicit refused); `Review.lean` R4 now runs |
| I8, J6: ground-witness recipes: the admissibility fixed point records, per reachable type, the first constructor with inhabited fields; `#logic_witness T` follows the recipes to `T.groundWitness : T`, kernel-checked (proof-side use is later work; `free` keeps its conservative rejection) | Q15 | `inhabitedRecipes`, `buildWitness`, `groundWitness`, `#logic_witness` in `Cleap/Meta/Admissible.lean`; `Cleap/Tests/Witness.lean` W1–W6 (box, base constructor second, mutual pair with one base case, refusal, shared field types `let`-bound so the value is linear in the recipe graph, constructor universes of the reached type) |
| J4, T7: IDs created below different sites of one supply never collide; `idAt` is injective; an argument hole is never a supply ID | D11, D27 | `Supply.Below`, `Supply.idAt_inj`, `Supply.id_below_sites_ne`, `Supply.arg_ne_id` (`Cleap/PreludeProofs.lean`); axioms pinned in `Cleap/Tests/Combinations.lean` |
| E1, E2: the exact IDs of the milestone query; a variable used three times across a call, and passed through an alias and a forwarding function, then unified | D11, D27 | `e1_ids`, `e2a`, `e2b`, `e2c` in `Cleap/Tests/Combinations.lean` |
| C1–C8: combinations through the verified search (alias × free × `=:=`; shared choice × guard; cut operand in both orders; closure over a free variable; tier 2 × shared variable; mutual pair; no conclusion from a low round; no evidence → no `R`, reason reported) | REPORT-3y lessons; L5, D27, H4 | `Cleap/Tests/Combinations.lean` |
| Step report | all of the above | `doc/reports/REPORT-3i.md` |
| I3, J7: run a plain definition, refinement a separate theorem, `Refining` a recorded bundle | L9 | rule P (`Cleap/Meta/Audit.lean`); counts 411 + 235 in `Cleap/Tests/Audit.lean` |

## 12. Requirements L13–L22 (design round of 15 December) → planned verification

L13–L22 were adopted from `doc/ARCHITECTURE.md` on 15 December, some reworded (`doc/DESIGN.md`, Requirements). Each row names the decisions that serve it, what verifies it today, and the step that is planned to close the gap. *Target* marks a requirement that is not yet met by design.

| Req | Decisions | Verified today by | Status | Planned |
| --- | --- | --- | --- | --- |
| L13 Constructive core | D29 | Audit rule G3: generated definitions use no axioms, up to rigid callees. 103 of 1,140 runtime theorems depend on `Classical.choice` (Fable, 15 December). | Partial; proofs are a *target* | A1: three-part audit, pinned exception list, decidable `Dep` |
| L14 Sorts and state validity | D28, D30 | Single-sort maps only (`Completes` for `N.L`, `Bool.L`). The cross-sort alias of REVIEW-24-36 §2 is admitted today. | Gap | R1 pins the counterexample; R2 proves compatibility on one product signature |
| L15 Independent source semantics | D34 | Nothing independent of the lifter. `Correspondence.lean` validates `add` against its skeleton. | Gap; *target* | S1: source rules; S2: paired validation with mutants |
| L16 Compositional evidence | D22 | Per-unit monotonicity is generated. Goodness of `sumTwo` is composed by hand. | Partial | E1: per-construct lemmas, composed by the case tree |
| L17 Answers preserve solution spaces | D28, D33 | `sumTwo` exactness (T1–T3) for ground answers only. | Gap for open answers | R1 (`positive`), R2 (joint `(x, y)` against `(x, z)`) |
| L18 Explicit observations | D33 | `SearchDiff.lean` compares multisets. | Contract stated; no interface exposes more | Before D24 and D25 |
| L19 Effective convergence | D23 | Exhaustiveness per round and for `Refining.search` (E2). No fairness result. | *Target* | F1 (Q18) |
| L20 Auditable assumptions | D29, D31 | Pinned `#print axioms` on milestone theorems. The audit stops at rigid callees by name, which violates L20. | Gap | A1 |
| L21 Representation independence | D11, D30 | Transport by whole-type isomorphisms; maps specified by valuations. | Partial | R2 (Q17) |
| L22 Explicit proof obligations | D32 | `#logic_evidence` records why a unit has no `Refining` bundle (C8). | Partial | E1: capability report per query, checked in CI |

## 13. Step R1 (TASK-R1.md): open answers and a negative control → verification

Step R1 serves L14 (sorts and state validity: the gap is pinned), L17 (answers preserve solution spaces: one finite answer for infinitely many solutions) and L19 (convergence: exhaustive means complete, a starved run claims nothing), through D10, D12, D23 and D28. Decisions K1–K5 are the brief's. Every headline theorem's axioms are pinned with `#guard_msgs` on `#print axioms`: at most `propext` and `Quot.sound` (after step A1), the concrete runs none.

| Theorem group (TASK-R1) | Serves | Verified by |
| --- | --- | --- |
| X1–X3: a well-scoped map that aliases a number hole to a pair hole; no ground term decodes at both sorts | L14, D28 (gap recorded, R2 closes it) | `x1`, `x2`, `x3`, `no_model` in `KicsLean/SortCounterexample.lean` |
| K1, K4: coverage with one valuation per answer; coverage of an exhaustive run from a search-free success theorem and soundness, thresholds combined by `max` | L17, L19, D23 | `Covers`, `Refining.covers_iff`, `Refining.answers_of_covers` in `KicsLean/OpenAnswer.lean` |
| Absence: an exhaustive empty run proves that the program has no answer at any fuel; values survive refinement | L19, D12 | `Refining.not_answers_of_empty`, `N.L.sem_approx` (`KicsLean/OpenAnswer.lean`); `sem_mono` (`Cleap/Tests/OpenAnswer.lean`) |
| D10: `=:=` demands no fuel under any valuation | L6, D10 | `N.L.need_unify` (`KicsLean/OpenAnswer.lean`) |
| K2: residual answers, decidable | L17 | `N.L.residual` (`KicsLean/OpenAnswer.lean`); checked on runs by `search1_result`, `searchAt_result` (O1, O2) |
| P1–P6: `positive` has one residual answer whose instances are exactly the positive numbers, at every fuel, for every exhaustive run | L17, L4 | `search1_result`, `sem_positive`, `search_sound`, `covers_iff`, `answer_instances`, `search_has_instance`, `answers_iff` in `Cleap/Tests/OpenAnswer.lean` |
| C1–C3: `x =:= succ x` is exhaustively empty, rejected by the occurs check; no answer by denotation and by the search alone | L19, D10, D12 | `cyclic_search`, `cyclic_rejected_by_occurs`, `cyclic_alias_otherwise` (O3, light form), `cyclic_no_answer`, `cyclic_absent`, `cyclic_not_covered` |
| C4: starved runs report `budgetCut`, not exhaustive, run every round, cover nothing | L19, D12, D23 | `starved`, `fed`, `starved_covers_nothing` |
| C5: a tier 2 identity on a free `Bool` exhausts (finite grounding), unlike `c5f` | L19, D31 | `c5b_exhausts` |
| G1–G3: `sumTo k` for every `k`: search-free success for fuel `m ≥ a + 1`, coverage of every exhaustive run, T1 of step 3i without a run | L17, L19 | `sem_sumTo`, `answers_iff`, `covers_iff`, `t1_searchFree`, `o4` (O4) in `Cleap/Tests/SumTo.lean` |
| Generated-code audit for R1's modules | L9, L13 | `#audit_generated` pinned at the end of `Cleap/Tests/SumTo.lean` |
| Step report | all of the above | `doc/reports/REPORT-R1.md` |

## 14. Step A1 (TASK-A1.md): audit and constructivity → verification

Step A1 serves L13 (constructive core) and L20 (auditable assumptions) through D29. For these two requirements this section supersedes the "Verified today" and "Status" columns of section 12. Decisions V1–V6 are the brief's.

| Requirement or decision | Serves | Verified by |
| --- | --- | --- |
| V1, D29 (1): generated definitions are structural; no boundary | L3, L9 | check 1 in `Cleap/Meta/Audit.lean` (`structuralViolations`, scope `inGeneratedScope`); F1, F2 (the recursion of `Nat.gcd`, and of a user's own well-founded function, is not the generated code's) in `Cleap/Tests/AuditSelfTest.lean` |
| V1, D29 (2): generated definitions use no axioms, up to the callees of their tier 2 calls; each axiom classified as computational or logical | L13 | check 2 (`check2Axioms`, `compAxioms`); F2 (stops at the wrapper), F4 (`compUse` not executable, `proofUse` logical) |
| V2: only check 2 stops, at a callee read off the audited term | L20 | `rigidCallee?`, `usedOutsideRigid`; F3 fails before and after an unrelated registration of the same wrapper; `#audit_report` lists the rigid callees where check 2 stopped |
| V1, D29 (3): a transitive axiom report over every constant, with paths | L13, L20 | check 3 (`axiomsOf`, `axiomReport`, `#audit_report`); F2 (path to `propext` through `Nat.gcd`), F3 (path to the fixture axiom through the helper, from the generated definition and from a theorem using the wrapper) |
| V3: profiles computed from axioms | L13 | `Profile.ofAxioms`; counts per profile pinned in `Cleap/Tests/Audit.lean`; headline profiles pinned with `#axiom_profile` (theorem E, `Refining.search_complete`, `mergeSpec`, the milestone's `answers_iff`, `search_exact`, `search_has_instance`, `toRef_add`, the T2 theorems A1–A6) |
| V4: an exception list that only shrinks; CI fails on a new dependency | L13, L20 | rule R9 of `lake exe audit` (`Audit/Main.lean`), list in `Audit/ExceptionData.lean`; F5 (`AuditFixtures/Classical.lean`), self-test list in `scripts/test-checks.sh`. Start: 121 declarations, 16 roots. End: empty |
| V5, A1.3: remove the classical roots without weakening a statement | L13 | `wellScoped_add_alias` by the occurs check (`occursF_antitone`, `occursF_succ_canon`); `decidableMergeCase` (`aliasSpec`, `step_spec`); `Probe.decidableEqCut` (`bfs_eq`); local proofs replacing twelve classical core lemmas. `KicsLean`: 103 of 1,140 theorems needed `Classical.choice`, now 0 of 1,147 |
| V6: no direct classical principle in migrated modules | L13 | `scripts/check-classical.sh` (C7), fixtures `AuditFixtures/ClassicalText.lean`, `AuditFixtures/ClassicalComments.lean` |
| Step report | all of the above | `doc/reports/REPORT-A1-audit.md` |

## 15. Step S1: independent source rules (`doc/TASK-S1.md`)

The first slice of L15's source semantics, in the library `CleapSource` (`Cleap/Source/`), which imports only Lean core and itself (D34, checked by CS1). Every headline theorem's axioms are pinned in `Cleap/Source/Axioms.lean`: at most `propext` and `Quot.sound` (L13's target, met here).

| Item (TASK-S1) | Requirements and decisions | Verified by |
| --- | --- | --- |
| S1a, S1b: typed syntax with intrinsically scoped de Bruijn variables, renaming, weakening | L15, D34 | `Ty`, `Var`, `Tm`, `Ren`, `Tm.rename`, `Tm.weaken` (`Cleap/Source/Syntax.lean`) |
| S1c: approximate values ordered by information, total values | L15, Q12 | `Val`, `Le` (`⊑`, reflexive, transitive, antisymmetric), `Total`, `Total.le_eq` (`Cleap/Source/Value.lean`) |
| S1d, S1e: finite derivability with call-time choice, observations | L4, L5, L6, Q12 | `Derives`, `Obs`, inversion equations `Derives.*_iff` (`Cleap/Source/Semantics.lean`) |
| R3: monotonicity in the observed value | L4 | `Derives.mono` |
| E1, E6: two uses of one binding share one value (call-time choice) | L5, D27 | `Examples.e1_obs`, `Examples.e6_obs` (`Cleap/Source/Examples.lean`) |
| E2: two evaluations of one expression are independent | L5, D27 | `Examples.e2_obs`, `Examples.e2_obs_four` |
| E3, E5: an undemanded failure is harmless; demand is per constructor and per field | L6, "Strict evaluation doesn't change the meaning" | `Examples.e3_obs`, `Examples.e5_obs` |
| E4: a demanded failure fails | L4 | `Examples.e4_obs` |
| E7: shadowing without capture | L15 | `Examples.e7_obs` |
| R1, R2: stability under weakening and under any renaming (context morphism, contraction included) | L15 | `Derives.weaken_iff`, `Derives.let_unused_iff`, `Derives.rename_iff` (`Cleap/Source/Renaming.lean`) |
| N1: an eager `let` loses E3 | L6 | `DerivesEager`, `eager_e3_no_obs`, `eager_disagrees_on_e3` (`Cleap/Source/Controls.lean`) |
| N2: substitution (run-time choice) admits `(0, 1)` for E1 | L5, D27 | `DerivesSubst`, `e1_subst_body`, `subst_e1_admits_01`, `subst_disagrees_on_e1` |
| E1b, E2b (beyond the brief): E1 and E2 at type `bit` through an equality test `same`, for step S2, whose runtime connects `bit`-shaped types but not pairs; N2 admits `one` for E1b | L5, D27, D34 | `Examples.e1b_obs`, `Examples.e2b_obs`, `subst_disagrees_on_e1b` |
| D1, D2: dependency direction | D34 | `scripts/check-source-deps.sh` (CS1) and its self-test, fixture `scripts/fixtures/source-deps-bad` |
| D3: pinned assumptions | L13, L20 | `Cleap/Source/Axioms.lean` |
| Step report | all of the above | `doc/reports/REPORT-S1.md` |

## 16. Step S2: translation validation (`doc/TASK-S2.md`)

Paired source/target theorems for the first queries, in the library `CleapBridge` (`Cleap/Bridge/`), which imports both `CleapSource` and `Cleap`; neither imports it (D34). The source side of every theorem is `Cleap.Source.Obs`, the target side `KicsLean.answers` on the generated `.L`. Every headline theorem's axioms are pinned in `Cleap/Bridge/Axioms.lean`: at most `propext` (L13's target, met).

| Item (TASK-S2) | Requirements and decisions | Verified by |
| --- | --- | --- |
| V4: per-construct meaning of generated code (constants, `choice2`, `fail`, `guard`, `cut`, any generated case on a two-constant type) | Q12, D34 | `sem_choice`, `sem_guard`, `sem_coin`, `IsCase`, `IsCase.sem` (`Cleap/Bridge/Target.lean`) |
| P1: `let x := coin; same x x` observes exactly what the generated code answers (`zero`), at every fuel. It tests the case tree: the generator substitutes the matched constant, so the shared choice ID is inspected once (REPORT-S2, finding 1) | L5, D27, D34, Q12 | `p1_ts`, `p1_st`, `p1` (`Cleap/Bridge/Paired.lean`) |
| P1p: the same through a pair, so the shared choice ID itself is inspected twice: this is the test of sharing through the ID | L5, D27 | `SourceTrees.e1p_obs`, `p1p` |
| P2: `same coin coin`: both bits, two choice IDs | L5, D27 | `p2_ts`, `p2_st`, `p2` |
| P3, P4: an undemanded failure (`let`, the second field of a pair) is harmless in the generated code too ("Strict evaluation doesn't change the meaning") | L6, D20 | `p3`, `p4`, `SourceTrees.e5m_obs` |
| M1: lost sharing breaks the target-to-source half | D27, D34 | `m1_e1pLost`, `m1_e1pLost_fails`, `m1_e1bLost_fails` (`Cleap/Bridge/Mutants.lean`) |
| M2: added sharing breaks the source-to-target half | L5, D34 | `m2_e2bShared`, `m2_e2bShared_fails` |
| M3: an eager `let` breaks the source-to-target half (target image of S1's N1) | L6, D34 | `m3_e3Eager`, `m3_e3Eager_fails` |
| V7, X1: the source term read from each user declaration is S1's hand-written tree | L15, D34 | `source%` (`Cleap/Bridge/Extract.lean`), `x1_*`, `p1_decl` (`Cleap/Bridge/ExtractTests.lean`) |
| X2: capture at the boundary where names become indices (REPORT-S1, finding 1) | L15 | `x2_e7`, `x2_shadowPair`, `x2_shadowMatch` |
| X3: constructs outside the fragment are rejected | L15 | pinned errors in `ExtractTests.lean` |
| A: pinned assumptions; generated code audited | L13, L20, D29 | `Cleap/Bridge/Axioms.lean` |
| Step report | all of the above | `doc/reports/REPORT-S2.md` |

**Remaining trusted step.** `source%` is unverified meta code; its outputs are checked by `rfl` against hand-written trees, so a paired theorem is about the user's declaration up to the reader's fidelity to Lean's `let`, `have` and `match`.

## 17. Step R2 (TASK-R2.md): sort-safe products → verification

Step R2 serves L14 (sorts and state validity), L17 (answers preserve solution spaces) and L21 (representation independence), through D10, D28 and D30, and answers Q17 for first-order products. Decisions Y1–Y8 are the brief's. Every headline theorem's axioms are pinned with `#guard_msgs` on `#print axioms`: at most `propext` and `Quot.sound`, the concrete runs none. For L14 this section supersedes the "Verified today" and "Status" columns of section 12: the gap is closed for the signature `nat | bool | prod`, except W3 for product-sorted variables (open obligation below); sums remain (REPORT-R2 §2.2).

| Theorem group (TASK-R2) | Serves | Verified by |
| --- | --- | --- |
| Z1, Y1: the closed signature, field sorts determined by position, sort predicate and witnesses | L14, D28, Q15 | `TypeCode`, `TypeCode.ctors`, `TypeCode.field`, `TypeCode.field_ctors`, `matchesTypeCode`, `matchesTypeCode_witness` (`KicsLean/Sorts.lean`) |
| Z2, Y2, Y3: sort context with data roots and branch sites; compatibility, decidable | L14, D28 | `TypingCtx`, `Site`, `typeCodeOf`, `Compatible`, `compatibleB_iff` |
| Z3: X1–X3 change status: the cross-sort map is well-scoped and not compatible | L14, D28 | `SortCounterexample.x4`; X1–X3 kept in `KicsLean/SortCounterexample.lean` |
| Z4: same-sort alias, independent pair holes, shared component compatible | L14 | `z4_sameTypeCode`, `z4_independent`, `z4_shared`, `z4_shared_wrong` |
| Z5–Z7: canonicalisation keeps sorts; binding, aliasing, merging, guard insertion and branch selection preserve compatibility | L14, D10, D28 | `typeCodeOf_canon`, `addAliasF_compatible`, `addBind_compatible`, `addBinds_compatible`, `checkConstraint_compatible`, `branchMaps_compatible`, `children_compatible` |
| Z8: a contradiction in the second field of a merge fails after the first field succeeded | L14, D10 | `z8`, `z8_agree` |
| Z9, Y5: one coherent, map-satisfying, sorted model per compatible well-scoped map, one completion per canonical class | L14, L17, D28 | `smodel`, `smodel_spec`, `smodel_canon` (`KicsLean/SortedModel.lean`) |
| Z10, Q17: indexed values against the raw image, with closure, decoding and round trips | L21, D30, Q17 | `IVal`, `IVal.encode_decode`, `IVal.decode_encode`, `IVal.decode_none`, `RVal.toI_toR`, `IVal.toR_toI`; comparison in REPORT-R2 §2.7 |
| Z11–Z13, Y4, Y6: typed terms per lifted type; the instance theorem over compatible states; compatibility carried through the search | L14, L4, D28 | `TermTyping` (instances `N.L`, `Bool.L`, `Pair.L`), `wellTyped_has_instance`, `searchAt_compatible`, `searchAt_has_instance_wellTyped` (`KicsLean/SortedSearch.lean`) |
| Z14: a free pair (the untyped model fails, the sorted one succeeds), a nested product with a repeated field, the counterexample typed but rejected | L14, Q15 | `freePair_untyped_fails`, `freePair_wellTyped`, `freePair_instances`, `nested_instances`, `nested_value`, `z14c_no_instance` (`KicsLean/SortedTests.lean`) |
| Z15, Y8: search completeness for tuple products | L4, L19 | `ScopedComplete`, `Pair.L.simulate`, `Pair.L.children_wellScoped`, `Pair.L.probe_agree`, `Pair.L.probe_approx`; instances `Agrees`, `Completes`, `LawfulProbe` (`KicsLean/Products.lean`) |
| Z16–Z18, Y7: joint answers `(x, y)`, `(x, z)` and the diagonal, for every exhaustive run; `(1, 7)` separates the first two | L17, L19, D28 | `pairSucc_covers_iff`, `pairFresh_covers_iff`, `pairDiag_covers_iff`, `separates`, `runs` (`KicsLean/ProductQueries.lean`) |
| **Open obligation:** W3 (reported maps are well-scoped) for programs with product-sorted variables; Z13 assumes it, Z14 checks it on its runs | L14 | Gap; planned in E1 (REPORT-R2 §2.5) |
| Step report | all of the above | `doc/reports/REPORT-R2.md` |

## 18. Step E1: evidence and tier 2 (`doc/TASK-E1.md`)

Rows are added as the parts of E1 merge. E1 also inherits R2's open obligation W3 for product-sorted variables (section 17).

| Item (TASK-E1) | Requirements and decisions | Verified by |
| --- | --- | --- |
| K1: fixed capability statements `iterates`, `good`; exactness derived from them | L22, D32 | `KicsLean.Capability.Iterates`, `GoodAtEveryFuel`, `exact_of` (`KicsLean/Capability.lean`) |
| K1: the capability `source`, stated in the bridge; S2's paired theorems registered | L15, L22, D34 | `Cleap.Bridge.SourceLevel`, `e1b_source` … `e5_source` (`Cleap/Bridge/Capability.lean`) |
| K2: hand-written proofs registered against the fixed statement, others rejected | L22 | `@[logic_capability q cap]` (`Cleap/Meta/Capability.lean`); `positive_good`, the rejected `wrong`, `wrong2` (`Cleap/Tests/Capability.lean`) |
| K3, T0, T9: per-query inventory with outcome kinds, rigid callees and axioms | L20, L22, D32 | `#logic_capabilities`, `#logic_outcomes`; pins in `Cleap/Tests/Capability.lean` |
| E1.1, T2: monotonicity through tier 2 calls (law A2 alone, `KnownMono`; generated `ApproxRefl` and `KnownMono` for connected types) | L16, L20, D31 | `KicsLean/RigidMono.lean` (`rigid1_mono'` … `rigidDec2_mono'`); `c5.R`, `(c5.R.search 8).flags.exhaustive` by `decide +kernel` (`Cleap/Tests/Combinations.lean`) |
| E1.1, T2: evidence for every group of a definition (match sites innermost first, then the main group or plain lift), and for the callers of match sites | J2, L16 | `liftGroup` (`Cleap/Meta/Lift.lean`), `calledLifts` (`Cleap/Meta/Evidence.lean`); `Cleap.Bridge.e1b.R`, the pinned reason for `e1p` (`Cleap/Bridge/Capability.lean`) |
| E1.2, K4, T1: syntax-directed monotonicity proofs, indexed by head symbol | K4 | `cleap_mono` (`Cleap/Meta/MonoTac.lean`); `e2b.R` under default heartbeats, `e2c` at 100,000 (`Cleap/Tests/Combinations.lean`) |
| T9: a forced resource outcome | K3 | `logic.evidence.maxHeartbeats`; `starved` (`Cleap/Tests/Capability.lean`) |
| E1.3, K5, T3: generated goodness, generic over `ScopeShape` (`GoodS Γ t := SW GuardOK Γ t`), with a generated scope predicate `T.L.SW` per connected type | L13, L22, G9, G10, K5 | `KicsLean/GoodGeneric.lean`, `KicsLean/RigidGood.lean`; `connectGoodness` (`Cleap/Meta/Connect.lean`); `Cleap/Meta/Goodness.lean` (`f.L.good`, `G_good_all`, `L_good_all`, `q.good`); `cleap_good` (`Cleap/Meta/MonoTac.lean`) |
| T3: generated `q.good` agrees with the hand proofs; `exact_of` from generated hypotheses only | L22 | `positive.good`, `sumTwo.good`, the `exact_of` example (`Cleap/Tests/Capability.lean`); `e1b` exact (`Cleap/Bridge/Capability.lean`) |
| E1.4, T4: the bundle `f.R a₁ …` of a definition with parameters, and its goodness `f.R.good`; capabilities reported for every argument | L17, L22, R1 K4 | `emitParamBundle` (`Cleap/Meta/Evidence.lean`), `goodParamBundle` (`Cleap/Meta/Goodness.lean`), `paramBundle` (`Cleap/Meta/Capability.lean`); `sumTo.R`, `R_eq`, `covers_iff` over `sumTo.R.good` (`Cleap/Tests/SumTo.lean`); the `sumTo` pin and `exact_of` example (`Cleap/Tests/Capability.lean`) |
| E1.4, T5: values survive refinement as a class law, `MonoSem`, generated for every connected type | R1 §2.5, L17 | `KicsLean/MonoSem.lean` (`MonoSem.transport`, `Refining.not_answers_of_empty'`); `T.L.instMonoSem` (`Cleap/Meta/Connect.lean`); `cyclic_absent'` (`Cleap/Tests/OpenAnswer.lean`) |

### 18.2 Step E1, tier 2 surface (parts E1.5 and E1.6)

Written by the thread for E1.5 and E1.6, which ran in parallel with E1.1–E1.4. Report: `doc/reports/REPORT-E1-tier2.md`.

| Item (TASK-E1) | Requirements and decisions | Verified by |
| --- | --- | --- |
| K8′ (revises K8): a precondition is requested with `if h : p x then f x h else failed`, or by supplying a proof; emitted as `rigidDec`/`rigidDec2`, proof erased | L8, D20, D21, Q19 | `liftRigid`, `liftDite`, `preconditionOf` (`Cleap/Meta/Lift.lean`) |
| T6a: a positive ground call equals the embedded result, in both forms | L8, D20 | `d62_embed`, `d62i_embed` (`Cleap/Tests/Precondition.lean`) |
| T6b: a negative call is `fail` | L8, D20 | `d60_fail` and its `#guard` |
| T6c: under a shared choice only the bad branch fails; condition and call see one value | L5, D27 | `dCoin`, `dShared`, `s3c`, `sc1`, `pc` |
| T6d: fuel 0 on a free argument: no answer, `narrowingCut`, not exhaustive | D12, D23 | `pFree` |
| T6f: the emitted term is the generic reading of `if h :` (make known, then decide) | D20, D21 | `dCoin_generic` (by `rfl`, no axioms) |
| T6g: refusals: proof not last, three value arguments, dependent result, undecidable, noncomputable or classical instance (K9), stronger condition, condition on an expression, other `if h :` shapes, partial application | L8, D21, D31 | pinned messages in `Cleap/Tests/Precondition.lean` |
| T7: noncanonical `OfNat` refused (D9); local non-default `Mul` accepted in scope, refused when passed explicitly out of scope; a `BEq` that disagrees with `=`: answers follow the instance; two instances that unfold to the same term accepted | D9, D31 | `Cleap/Tests/RigidInstances.lean` |
| T8a: a rigid identity on a free `Bool` is exhaustive from fuel 1 | L3, D20 | `idFreeB` (`Cleap/Tests/Grounding.lean`) |
| T8b: on a free `N`, `narrowingCut` at fuels 0–8, and no fuel and no budget is exhaustive | L3, D20, D23 | `idFree_never_exhaustive`; generic `bfs_clean`, `probe_known_cut`, `searchAt_known_hole_not_exhaustive` (`KicsLean/Grounding.lean`); axioms pinned (`propext`, `Quot.sound`) |
| T8c: `failed` against a free `N`, both argument orders (strict left to right) | D20 | `failFirst`, `freeFirst` |

## 19. Step F1: fairness and cost (`doc/TASK-F1.md`)

| Item (TASK-F1) | Requirements and decisions | Verified by |
| --- | --- | --- |
| F1.0, K2, K8, K12, T0: resources as stages, the accumulated search over any stages, the coupled schedule; the old search is the constant-budget instance | L19, D23, Q18 | `KicsLean/Fair.lean` (`Stage`, `searchStages`, `fairStages`, `Refining.searchFair`, `searchRounds_eq_searchStages`); `t0` (`Cleap/Tests/Fairness.lean`) |
| F1.1, T1–T4: which resource ran out; a round is not monotone in fuel at fixed nodes; the growing competitor; the conjunction | D23, D33 | `t1`, `t2`, `behind2_never` (every `k`), `behind2_answers`, `branch2_fits`, `behind2_fair`, `conj_fair` (`Cleap/Tests/Fairness.lean`) |
| F1.2, K7, T5: soundness, E2, exactness, coverage and absence over any nonempty stage list sorted by fuel; coverage grows with the stages | L4, L17, D23 | `KicsLean/FairSound.lean` (`Refining.searchOver_complete`, `searchOver_covers_iff`, `searchOver_not_answers_of_empty`, `searchStages_prefix`); `sumTo_covers_iff_fair` |
| F1.3, K1, K5, K6, T6: breadth-first search visits level by level; a derivation persists at more fuel; fair discovery over any stages and at the coupled schedule with a computable bound; the denotational corollary | L19, Q18, Q20 | `KicsLean/Levels.lean` (`bfs_levels`, `levelCount_le_width`), `KicsLean/FairDiscovery.lean` (`Derivation.mono`, `Refining.searchOver_discovers`, `searchFair_discovers`, `answers_discovered`); `behind2_discovered` |
| T7: bounded branching is needed | Q20 | `wide_missed` (observed for six stages) |
| F1.4, K9, T8: inspections against fuel in ground and narrowing modes; nodes; the replay bound | ADOPTION F1 | `KicsLean/Cost.lean` (`addT_fst`, `addT_snd`, `add.L_ofNat`, `add.L_need`, `add.L_hole_iff`, `need_le_inspections`), `Refining.searchFair_totalNodes_le`; `ground_nodes`, `sumTo_nodes`, `sumTo3_replay` (`Cleap/Tests/Cost.lean`) |
| F1.5, K10, T9: depth-first search is not fair under the coupled schedule | L7 | `KicsLean/DepthFirst.lean` (test-only); `dfs_contrast_bfs`, `dfs_contrast_misses`, `dfs_contrast_finds` (observed for six stages) |

## 20. Step C1, first slice: checked constraint steps (`doc/TASK-C1.md`)

| Item (TASK-C1) | Requirements and decisions | Verified by |
| --- | --- | --- |
| C1.0, K1–K3, T0: the model relation before any checker; linear integer atoms | L17, D13, D15 (deviation) | `KicsLean/Linear.lean` (`Lin`, `Atom`, `Models`, `eval_add`, `eval_scale`); `checkDerive` has no axioms |
| C1.1, T1–T5: derivation, closure, split and model laws; false certificates rejected; the sign test is needed | L4, L9, D14 | `checkDerive_sound`, `checkClose_sound`, `split_sound`, `checkModel_sound`; `t1_derives`, `t2_closed`, `t3_cover`, `t4_model`, `t5_*`, `t5_mutant_unsound` (`Cleap/Tests/Solver.lean`) |
| C1.2, K4–K6, T6: the checked driver over any untrusted solver | L9, D14 | `KicsLean/Solver.lean` (`solve_models_iff`, `solve_all_closed`, `solve_model_sound`); `t6_liar`, `t6_fuel0`, `t6_unknown`, `t6_splitter`, `t6_k5` |
| C1.3, K8, K14, T7, T8: exact projection or none; entailed-atom removal with its precondition | L17, L18, Q8 | `project_iff`, `dropEntailed_iff`; `t7_law`, `t7_mutant_fails`, `t7_none`, `t8_law`, `t8_unchecked` |
| C1.4, K9–K13, T9–T12: atoms on a query's answers; coverage with atoms; the first `undecided` | L4, L17, D12 | `KicsLean/Constrained.lean` (`coversC_bridge_iff`, `Refining.bridge_complete`, `storeModel_models`, `Refining.witnessed_sound`, `bridge_exhaustive`, `bridge_fuel0`); `t10_covers`, `t11_covers`, `t11_shown`, `t12`, `positive_x0`, `alias_x0y1`, `positive_x2y1_covers` (`Cleap/Tests/Constrained.lean`) |
| C1.5, K15, T13: counts, order and value merging are not promised | L18, D33 | `multiplicity`, `order`, `rounds`, `merge_loses` (`Cleap/Tests/Exhibits.lean`) |
| C1.R: capsules, counts, order, parallel search need a decision before C2 | D23–D25, D33 | `doc/REVIEW-D23-25.md` (open, Tim's decision) |

## 21. Design round of 16 December (`doc/REVIEW-39-53.md`) → planned verification

The review's three counterexamples were run on Lean 4.25.0 and hold: `zeroDivisor` and `hiddenDemand` on PR 47 at `f132a64`, and `positive` with the atom `x = 0` on `main` at `56a8b6c`. Sections 22, 23 and 24 are reserved for steps E2, C1b and S3.

| Decision or question | Requirements | Evidence today | Planned |
| --- | --- | --- | --- |
| D35 Checked conditionals test their condition first | L6, L8, L15 | PR 47 emits the strict call: `zeroDivisor` is never exhaustive; `hiddenDemand` is accepted and answers 1 | E2: K1, K2, tests P1–P8 |
| D36 A store model is not a witness | L14, L17, L22 | `bridge` labels `positive` with `x = 0` as `confirmed [0, 0]`, nothing undecided | C1b: labels, checked witness, exact store with both directions |
| D32 Source-level claims bound to the extracted term | L15, L22 | `statementOf .source` unifies the term and encoding with the registered theorem | S3: fixed statement, faithful encoding class, negative fixtures |
| D14 One work account across splits | L3 | `solve` passes the remaining fuel to both children | C1b: threaded budget, call and leaf bounds |
| D23 No stage run is not exhaustive | L19 | An empty stage list reports `Flags.none` | C1b (optional part) |
| D28 One invariant for scope and sorts | L14 | Separate `TermTyping` and `ScopedComplete`; well-scopedness of product-sorted maps checked per run | P1, after E2 |
| D24, D25, D33 Abstract bag; order unobservable; counts for ground capsules (Tim accepted `doc/REVIEW-D23-25.md` on 16 December) | L18 | Step C1's exhibits (`multiplicity`, `order`, `merge_loses`) | Capsules, after C1b |
| Q21 Field sorts under sums | L14 | Position-determined field sorts only (`TypeCode.field`) | Before any sum type is connected |
| Q22 What a count means beyond ground capsules | L15, L18 | None; the source judgement is a relation | A source trace semantics that agrees with the ground case on five pinned examples |

## 22. Step E2: checked conditionals that test their condition first (`doc/TASK-E2.md`)

Revises PR 47 (§18.2). Report: `doc/reports/REPORT-E1-tier2.md`, section "Step E2".

| Item (TASK-E2) | Requirements and decisions | Verified by |
| --- | --- | --- |
| E2.0: PR 47 integrated with main; both test families and module lists active | CHECKS | merge commit; `CleapTests.lean`, `KicsLean.lean`, `scripts/check-classical.sh` |
| K2, P2: the condition is the callee's predicate at local value arguments, before unfolding; `hiddenDemand` refused, naming the subterm | D35, D31 | `guardDiff`, `liftRigid` (`Cleap/Meta/Lift.lean`); `hiddenDemand` (`Cleap/Tests/Precondition.lean`) |
| K1: condition-first demand; A6 agreement with the strict call when the condition mentions every argument | D35, D20 | `rigidCond2a`, `rigidCond2b` (`KicsLean/Rigid.lean`); `rigidDec_condFirst`, `rigidDec2_condFirst` (`KicsLean/RigidCond.lean`) |
| A1–A5, A7: adequacy, monotonicity, goodness, soundness, completeness with the fuel each outcome needs, refinement of the strict call | D35, L16 | `KicsLean/RigidCond.lean`; axioms pinned (none) in `Cleap/Tests/Precondition.lean` |
| K7, P8: generated `iterates`, `good`, `exact` for queries using the form | D32, L22 | `rigidCond2a_mono'`, `…_good'` registered in `Cleap/Meta/Evidence.lean`, `Cleap/Meta/Goodness.lean`; `#logic_outcomes` pins for `zeroDivisor`, `sharedOut`, `p4` |
| P1: `zeroDivisor` exhaustive and empty at fuel 0, 1, 4 | D35 | `zeroDivisor` |
| P3: a shared choice outside the condition | L5, D27 | `sharedOut` |
| P4: the zero branch fails without narrowing the free dividend | D35 | `p4`, `p4_zero_branch` |
| K4, P5: a direct call with a proof about an unknown argument stays strict | D20 | `subSelf`, `subSelf_strict` |
| K5, P6: a nondefault decider is the one decided at run time | D31 | `p6`, `p6_term` |
| P7: PR 47's tests: T6f changed to the condition-first term (`dCoin_generic`), the rest unchanged | D35 | `Cleap/Tests/Precondition.lean`, `Cleap/Tests/Grounding.lean` |

## 23. Step C1b: witnesses, exact stores and one work account (`doc/TASK-C1b.md`)

| Item (TASK-C1b) | Requirements and decisions | Verified by |
| --- | --- | --- |
| C1b.0, R0, T1, T2: the two counterexamples as regressions | L17, L22, D36 | `positive_x0_never` (every solver and solver fuel: never witnessed), `positive_x0`, `alias_x0y1` (`Cleap/Tests/Constrained.lean`) |
| C1b.1, W1–W4, R1–R3, T4–T6 (relaxed halves): labels `witnessed` / `storeModel` / `unresolved`; a checked joint witness; `undecided` unless every kept answer is witnessed | L4, L17, D12, D36 | `KicsLean/Constrained.lean` (`lift`, `labelModel`, `Refining.witnessed_sound`, `Refining.bridge_exhaustive'`, `coversC_bridge_iff`, `Refining.bridge_complete`); `positive_x2y1`, `positive_x2y1_covers`, `positive_x2_relaxed`, `positive_ge1`, `t10_shape`, `t11_shown` |
| C1b.2, W5–W7, X1–X4, T2–T5, T7: the exact store of the Peano part; both directions; the exact bridge | L14, L17, D36 | `KicsLean/ExactStore.lean` (`exactStore`, `exactStore_sound` X1, `exactStore_complete` X2, `exactStore_law` W6, `exact_pins_add` X3a, `bridgeX`, `coversC_bridgeX_iff`, `Refining.witnessedX_sound`, `Refining.bridgeX_exhaustive'`, `Refining.bridgeX_complete`); `x4_certificate`, `t3_closed`, `t2_closed`, `t4_exact`, `t4_covers`, `t4_large`, `t5_exact`, `t7_pair` (`Cleap/Tests/ExactStore.lean`) |
| C1b.4, W9, T9: a constrained result carries its context; out-of-range atoms are refused | L17, L22, D36 | `CResult.vars`, `CResult.atoms`; `constrained`, `Refusal.atomOutOfRange`, `atomsWithin`; `t9_refused`, `t9_refusal` |
| C1b.3, W8, B1, T8: one work account across the children of a split | L3, D14 | `KicsLean/Solver.lean` (`solveW`, `solve_models_iff` unchanged, `solve_leaves_le`, `solveW_leaves_le`); `t8_account` (`Cleap/Tests/Solver.lean`) |
| C1b.5, W10, T10: a run of no stages is not exhaustive | L19, D23 | `Flags.noRun`, `startAcc` (`KicsLean/Fair.lean`); `Refining.searchOver_nil`, `Refining.searchOver_ne_nil`, `search_eq_searchOver` (`KicsLean/FairSound.lean`); `t10_no_stages` (`Cleap/Tests/Fairness.lean`) |
| Report | — | `doc/reports/REPORT-C1b.md` (findings against D36 and W1–W10) |

## 24. Step S3: source slice with unknowns, and source claims bound to the source (`doc/TASK-S3.md`)

| Item (TASK-S3) | Requirements and decisions | Verified by |
| --- | --- | --- |
| S3.0, G1, C1: the statement of `source` is fixed in full: the term the reader extracts, `source% q`, and the registered encoding | L15, L22, D32 | `Cleap/Meta/Capability.lean` (`statementOf`, `sourceTermOf`, `faithfulOf`); `Cleap/Bridge/Statement.lean` (`SourceLevel`) |
| G2, C1: faithful encodings, a class with four laws (injective, onto, total, preserves constructors), instances for `Bit` and the Peano numbers; the constructor list checked against the declared constructors | L15, L22, D32 | `Cleap/Bridge/Faithful.lean` (`Faithful`, `Ctors`, `Preserves`); instances in `Cleap/Bridge/Capability.lean` and `Cleap/Bridge/OpenPaired.lean`; `checkFaithfulCtors`, `#logic_encoding` |
| C2, C3, C5: true theorems with a constant encoding, another tree, or the swapped encoding are refused as `source`; C3 accepted through an equivalence (G3) | L22, D32 | `Cleap/Bridge/CapabilityFixtures.lean` (`c2_true`, `c3_true`, `coin_equiv`, `c3_source`, `swapEnc_*`, `c5_true`, `swappedInstance`; refusals pinned) |
| G3: other pairings register as `paired`, printed with their term and encoding; `SourceLevel.of_obs_iff` | L22 | `Capability.paired`, `pairedOf`; pinned `#logic_capabilities e2b` in `CapabilityFixtures.lean` |
| C4, G4: the five queries of S2 keep `source`, restated about `source% q` | L15, D32 | `e1b_source` … `e5_source` (`Cleap/Bridge/Capability.lean`), pinned in `Cleap/Bridge/Axioms.lean` |
| S3.1, G5–G7: numbers, unknowns, strict equality on total values, guards | L15, L17, D34, Q12 | `Cleap/Source/{Syntax,Value,Semantics}.lean` (`Tm.free`, `Tm.eq`, `Tm.guard`, `Tm.caseNat`; `Derives.free`, `Derives.eq`, `Derives.guard`) |
| R1–R3 with the new constructs | L15 | `Derives.rename_iff`, `Derives.weaken_iff`, `Derives.mono` (`Cleap/Source/{Renaming,Semantics}.lean`) |
| S3.2, U1–U8 (both directions) | L15, L17 | `Cleap/Source/Unknowns.lean` (`u1_obs` … `u8_obs`) |
| N3, N4: an unknown re-chosen at each use; equality on agreement of approximations | L15 | `Cleap/Source/UnknownControls.lean` (`rechoose_disagrees_on_u2`, `approxEq_disagrees_on_u5`) |
| S3.3, X1: the reader reads `free`, `=:=`, `&>`, the Peano constructors and a `match` on a number | L15, D34 | `Cleap/Bridge/Extract.lean`; `x1_positive`, `x1_cyclic`, `x1_u6q`, `x1_pred` (`OpenPaired.lean`), `x1_usesFree`, `x1_guardedBit` (`ExtractTests.lean`) |
| B1–B3: `positive`, `cyclic` and U6 as a query paired with the source and registered as `source` | L15, L17, L22 | `b1`, `b2`, `u6q_no_answer`, `b3` (`Cleap/Bridge/OpenPaired.lean`); pinned in `Cleap/Bridge/AxiomsOpen.lean` |
| M4: a mutant of `positive` with a fresh result answers `zero`, which the source excludes | L15 | `positiveM_answers_zero`, `m4` |
| S3.4: the argument-order regression for checked conditionals; the callee's order governs | L6, D35 | `aFailsBFree`, `aFreeBFails`, `aFailsBFree_emitted`, `aFailsBFree_fail` (`Cleap/Tests/Precondition.lean`) |
| Report | — | `doc/reports/REPORT-S3.md` (findings against D32, D34, G1–G8; section 6 for S3.4) |

## 25. Step C2: capsules (`doc/TASK-C2.md`; C2a sets, C2b counts)

| Item (TASK-C2) | Requirements and decisions | Verified by |
| --- | --- | --- |
| P1: an abstract bag whose eliminators can't observe order | L18, D24, D33 | `KicsLean/Capsule.lean` (`Bag`, `Bag.isEmpty`, `Bag.member`, `Bag.any`, `Bag.all`, `member_iff`, `isEmpty_iff`, `ofList_perm`); `swapped` (`Cleap/Tests/Capsule.lean`) |
| P2, P3: decided only at an exhaustive round with ground answers | L2, L4, L5, D24, D36 | `capsule_decided`, `capsule_undecided_of_not_exhaustive`, `capsule_undecided_of_rounds`; `endless_undecided`, `budget_cut`, `positive_undecided` |
| C1–C3: membership, emptiness and agreement are the denotation's | L4, D24 | `capsule_mem_iff`, `capsule_isEmpty_iff`, `capsule_decided_agree`; `zero_capsules`, `zero2_mem_iff`, `repeated_round`, `outer_choice` |
| C2b G1: counts only behind a static no-variables gate | L18, D24, D33, Q22; REVIEW-D23-25 Q2 | `KicsLean/CapsuleCount.lean` (`HoleFree`, `VarFree`, `CountedBag` with a private constructor, `capsuleCounted`); `zero1_not_varFree` (`Cleap/Tests/CapsuleCount.lean`) |
| C2b G2: size, count and an order-independent fold; D33's law as a special case | L18, D33; TASK-C2 P5 | `perm_foldl`, `rightComm_of`, `CountedBag.fold`, `CountedBag.reduce`, `CountedBag.size`, `CountedBag.count`; `folds` |
| C2b G3: counts cohere with the set level | D24, D33 | `CountedBag.count_pos_iff`, `CountedBag.size_eq_zero_iff`, `forget_capsuleCounted`, `capsuleCounted_decided` |
| C2b G4: the bag, counts included, is stable across fuel for the actual schedule | L2, D24; REVIEW-39-53 §5 (questions 4, 5) | `rounds_extend`, `searchRounds_append`, `searchRounds_last`, `Refining.search_stable`, `capsule_stable`, `capsuleCounted_stable`; `replay` |
| C2b G5: the five-row table of REVIEW-39-53 §5 and its extra cases | D33, Q22 | `row_zero`, `row_zero2`, `row_unused`, `row_shared`, `row_two`, `extra_sameArms`, `extra_outer` |
| C2b: report | | `doc/reports/REPORT-C2.md` |

## 26. Step C4: parallel search, first slice (`doc/TASK-C4.md`)

| Item (TASK-C4) | Requirements and decisions | Verified by |
| --- | --- | --- |
| P1: a deterministic budget split | D25; REVIEW-D23-25 Q7 | `KicsLean/Parallel.lean` (`split`, `split_length`, `split_sum`, `split_share_ge`) |
| P2: completion order is unobservable | L18, D25, D33 | `Schedule`, `mergeAll_closed`, `mergeAll_perm`, `parSearchAt_schedule`, `parSearchAt_bag`; `all_orders`, `reversed_eq` (`Cleap/Tests/Parallel.lean`) |
| P3: the version with tasks is the model | D25 | `parRoundTasks_eq`; `tasks_eq` |
| P4: every answer is a node of the tree, at every budget and order | L2, L7 | `bfs_real`, `recordAll_real`, `parRound_sound` |
| P5: agreement with the sequential round when neither stops for budget (answers up to order, flags, node count) | L7 (G7), D25 | `subtree`, `Full`, `bfs_trace`, `visited_levels`, `nodes_agree`, `parRound_agrees`, `parSearchAt_agrees` |
| P6: the same bag, counts included | D33 | `parSearchAt_bag_eq`; `rows_parallel` |
| A deterministic split can starve a branch | REVIEW-39-53 §5 | `starved` (flags honest; twice the budget finishes) |
| Rejected: a shared budget counter | D25 | `shared_counter_depends_on_order` |
| Report | | `doc/reports/REPORT-C4.md` |

## 27. L23, architectural integrity

[Requirement](DESIGN.md#requirements) · [Review process](ARCHITECTURE.md#9-architectural-integrity) · [First application](REVIEW-55-61.md#applying-l23-to-c3-and-earlier-decisions)

Evidence for L23 is a reviewable decision record. Check that it answers the from-scratch question, gives a distinguishing example or criterion, and separates the preferred design from migration work. Track any interim compromise through its stated reconsideration trigger.

The C3 review revisits D13, D23 and D36 against the inconsistent-guards example, replay with residuals and the failed witness lift. These are recommendations pending the C3 decision. This entry records neither an implementation proof nor a completed audit of earlier decisions.

## 28. Unifiers with and without proved laws (16 December 2026)

Tim asked whether `=:=` accepts unverified unifiers. Reviewed with Fable (no escalation).

| Item | Requirements and decisions | Verified by |
| --- | --- | --- |
| The surface `=:=` reaches only proved unifiers: `N.L`, `Bool.L` and their transports to connected generated types; any other type is refused | L9, D10, D30 | `Cleap/Meta/Lift.lean` (gate on `connectionExt`); Q4 (`Cleap/Tests/Constraints.lean`) |
| The runtime's unifiers for lists and pairs have no proved laws, so their `Unify` instances are scoped to `KicsLean.Unverified` and used only by tests and exhibits | L9 | `KicsLean/Lifted.lean`; negative tests in `Cleap/Tests/Connect.lean` (no instance without `open scoped KicsLean.Unverified`) |
| Laws for the pair and list unifiers; a `LawfulUnify` class that the surface gate and `Transport.unify` would require | L9, D10, D28 | Open: with R2's open obligation on product-sorted maps (planned under E1) |

## 29. Design round after steps E2, C1b, C2 and C4 (`doc/REVIEW-55-61.md`) → planned verification

Astra's two capsule examples were run on Lean 4.25.0 at `3288516` and hold: a client eliminator built with `Quotient.lift` reads 1 and 2 from the set-level capsules of `zero1` and `zero2`; and a query that matches on a free Boolean with zero on both arms gives two answers, while the term it narrows to has no hole or guard. Sections 24, 30 and 31 are reserved for steps S3, C3a and C2c.

| Decision or question | Requirements | Evidence today | Planned |
| --- | --- | --- | --- |
| D37 Branch record for theory atoms | L12, L14, L17, L21, L23 | `Constraint.atom` is a stub; atoms attach to a query (`bridgeX`) | C3a: `Valid`, `Holds`, posting, a leaf-checking reference search, three separate theorems; then C3b–C3d |
| D24 Set-level result hides counts | L18 | `Bag` is the permutation quotient; `visibleSize` reads multiplicity | C2c: the membership quotient, `forget` commuting with evaluation |
| D33 Count gate on the source | L18 | `VarFree` inspects the evaluated term; `boolZero`'s shape passes it | C2c: a generator-checked source certificate now; a provenance invariant after P1 |
| D32 Faithful encoding | L15, L22 | Only the program is fixed at registration | S3, with the totality and constructor laws and a bit-swap fixture |
| D35 Order of triggering arguments | L6 | Callee order, untested when the condition names them differently | S3.4 (optional): one regression and a statement of which order governs |
| D14 Solver credit across calls | L3 | One account within a call (`solve_leaves_le`) | C3b: credit threaded through guards and divided at forks |
| D23 Accumulation with residual atoms | L4, L17 | Suppression by equal binding maps (`Accumulated.lean`), sound for bindings only | C3c: self-contained rounds first; suppression only with a coverage proof |
| D25 Tasks bounded by work | L10 | Task creation is not bounded by nodes visited | Before solver calls run in parallel rounds (C3c) |
| D36 X3b: a checked exact-store model is always witnessed | L17 | X3a proved; the runtime check stays | C3a reports whether the shorter route works at the leaf |

### L23 applied to the decisions this round changes

Section 27 records D13, D23 and D36. This round adds:

| Decision | Original assumption | What is known now | Outcome |
| --- | --- | --- | --- |
| D24, D33 capsule result | An abstract bag with a private counted constructor hides counts | Any function that respects permutation, such as length, descends to the bag (run) | **Revise:** two quotients, membership for the ordinary result and permutation for the counted one. Preferred from scratch too: the type should carry exactly the observations D33 allows |
| D33 count gate | No hole or guard in the evaluated term means no variable | Narrowing replaces a data hole by a choice (run) | **Revise:** the gate is a property of the source. Preferred: a kernel-checked provenance invariant; interim: a generator check, removed when P1 gives generated programs a sort context |
| D12 `undecided` | The flag is raised where an obligation is first left open | A guarded failure must still be exhaustively empty | **Revise:** computed from the candidates that survive unresolved |
| D14 work account | One budget per branch | Shared within a call since C1b; a fresh allowance per guard would defeat it | **Retain**, and extend across calls in C3b |

## 30. Step C3a: theory atoms inside the search (`doc/TASK-C3a.md`)

Implements section 29's row D37 for its first slice. Report: `doc/reports/REPORT-C3a.md`.

| Item (TASK-C3a) | Requirements and decisions | Verified by |
| --- | --- | --- |
| K1: the payload is a linear integer atom over IDs | L12, D37 | `LinAtom` (`KicsLean/Core.lean`); no other module needed repair |
| K2, K3, T1: one theory module; truth under a valuation; renaming to columns; the check is sound for truth | L12, L14, D37, Q23 | `KicsLean/AtomTheory.lean` (`LinAtom.truth`, `truth_iff`, `AtomLog.true_iff`, `closed_no_truth`) |
| K4–K6: branch record, `Valid`, `Holds` | L17, L21, D37 | `KicsLean/Branch.lean` (`Branch`, `Branch.Valid`, `Branch.Holds`) |
| V1: posting and binding steps keep `Valid` | L21, D37 | `Branch.Valid.post`, `Branch.Valid.extend`, `bchildren_valid`, `bbfs_valid` |
| V2: a valid branch need not hold | L21, D37 | `b1_valid`, `b1_unsat` (`Cleap/Tests/Branch.lean`); `exists_model` unchanged |
| K7, V3: only demanded guards post; idempotence; clash; progress | L21, D37 | `N.L.bprobe`, `N.L.post_idem`, `N.L.post_clash`, `post_fresh`, `post_not_again`; B3, B8 |
| K8–K10: leaf check on the exact store; per-answer logs; `undecided` computed | L14, L17, D36, D37 | `KicsLean/BranchSearch.lean` (`leafLabel`, `searchB`); B1, B2, B4, B5, B7, B9 |
| S1–S4: soundness of instances, coverage of candidates, presence, exhaustive rounds | L4, L14, L17, D36 | `searchB_sound`, `searchB_covers`, `searchB_witnessed`, `searchB_exhaustive`; B6 (`b6_exact`) |
| K5: dead and non-number references refused | L21, D28 | `LinAtom.refsOK`; B10 |
| A1: no atom guards, same as `bfs` | L23, D37 | `searchB_noAtom` |
| A2: one root guard, same coverage as `bridgeX` | L23, D36 | `searchB_root_iff` |
| K12: the binding-only search must not call an atom-guarded term exhaustively empty | L4, D12, D37 | `Check.atom`, `Constraint.gate`, `N.L.sem_semA`, `Bool.L.sem_semA`; `b11`, `b11_b7`, `b11_b8`, `b11_generated` (report §5) |
| One meaning for atoms, or `sem` as the binding-only approximation | L23, D37 | Open: design review before C3d (report §5); `sem_semA` bridges meanwhile |
| Refutation at guards; credit across guards and forks | L3, D14 | Open: C3b (report §4) |

## 31. Step C2c: capsules that can't reveal counts, and a count gate on the source (`doc/TASK-C2c.md`)

Revises section 25's rows P1 and C2b G1 (`doc/REVIEW-55-61.md`, #58–59).

| Item (TASK-C2c) | Requirements and decisions | Verified by |
| --- | --- | --- |
| M1, Q1: the set-level result is lists up to the same members; `[0]` and `[0, 0]` are equal | L18, D24, D33 | `KicsLean/Capsule.lean` (`MemSet`, `MemSet.ofList_dup`, `ofList_zero_dup`, `ofList_eq_iff`, `ext`, `observe_dup`) |
| R1: a client can't read multiplicity from a capsule | L18, D24 | `visibleSize`, `visibleSize'` (`Cleap/Tests/Capsule.lean`, errors pinned) |
| Q2: the set-level laws over `MemSet`; decided capsules are equal | L4, D24 | `capsule_mem_iff`, `capsule_isEmpty_iff`, `capsule_decided_agree`, `capsule_decided_eq`, `capsule_undecided_of_not_exhaustive`, `capsule_undecided_of_rounds` |
| R2: `zero1` and `zero2` have equal set-level capsules | L18, D24 | `zero_capsules_eq`; `row_zero2`; `zero1`'s refusal (`Cleap/Tests/CapsuleCount.lean`) |
| M2, Q3: the permutation quotient only behind `CountedBag`; `forget` commutes with evaluation | D24, D33 | `KicsLean/CapsuleCount.lean` (`Bag`, `Bag.toMemSet`, `CountedBag.forget`, `groundAnswers`, `forget_capsuleCounted`, `capsuleCounted_count`) |
| Q4: counts stable across fuel; count laws | L2, D33 | `groundAnswers_stable`, `capsule_stable`, `capsuleCounted_stable`, `CountedBag.count_pos_iff`, `CountedBag.size_eq_zero_iff`; `replay`, `folds` |
| M3, M4: the count gate is a property of the source, checked by a trusted metaprogram and recorded | L18, L20, L22, D33, Q22 | `Cleap/Meta/CountGate.lean` (`checkSource`, `countGateExt`, `count_gate`, `#count_gate`); R3–R5 refusals and the report, pinned (`Cleap/Tests/CapsuleCount.lean`) |
| M4: no gate is made without the source check | L20, D29 | `CountGate` (private constructor) and `#count_gate_audit` (every mention of the gate), pinned in `Cleap/Tests/CapsuleCount.lean` and `Cleap/Tests/Audit.lean`, with the fixtures `bypassFixture` (the `constructor` tactic), `transportFixture` (definitional equality of programs) and `consumeFixture` (a gate used at another program); `gateProgExt`; an implicit bundle `q.R` must be generated |
| M3: the walk sees `free` hidden in a plain definition | L20, D33 | `reachesFree`; the refusal of `viaWrapper` (`Cleap/Tests/CapsuleCount.lean`) |
| The gate audit as a rule of `lake exe audit` | L20, D29 | Open: when `Audit/Main.lean` is next changed |
| Rows 4, 5 and the shared extra through `count_gate` | D28, D33 | Open: when generated products get a `Refining` bundle |
| A `count` row in `#logic_capabilities` | L22 | Open: after S3 (`Cleap/Meta/Capability.lean`) |
| M6, G1: the term-level condition is necessary, not sufficient | D33 | `HoleFreeRuns` (was `VarFree`), the field `CountGate.holeFree`; `narrow_holeFree`; `boolZero_two` |
| R6, R7: the five rows and the parallel rows unchanged | D33, L7 | `row_zero`, `row_zero2`, `row_unused` (gated); `row_shared`, `row_two`, `extra_sameArms` (ground answer list); `extra_outer`; `rows_parallel` (`Cleap/Tests/Parallel.lean`) |
| M5, G2 (optional): the provenance invariant on hand-built programs | L23, D28, D33 | `Prov`, `Provenance`, `Prov.noVar`, `zeroOrZero_provenance`, `boolZeroShape_not_provenance`, `boolZeroShape_mislabelled` (`Cleap/Tests/CapsuleCount.lean`) |
| M5 in the library: the invariant generated for each query, replacing the source check and the audit | L23, D28 | Open: after step P1 gives generated programs a sort context |
| Report | | `doc/reports/REPORT-C2.md` §4 |

## 32. Step C3b: pruning at guards, with the solver credit threaded

No TASK brief: the plan is Fable's, recorded in `doc/reports/REPORT-C3b.md`.

| Item | Requirements and decisions | Verified by |
| --- | --- | --- |
| A refuted branch holds under no valuation | L14, D36, D37 | `refute_sound` (`KicsLean/BranchPrune.lean`), from `closed_no_truth` |
| Soundness, coverage, presence and exhaustive rounds for the pruned search | L4, L14, L17, D36 | `searchP_sound`, `searchP_covers`, `searchP_witnessed`, `searchP_exhaustive` |
| Pruning sets no flag; an inconclusive check sets nothing | D12 | `pvisit_budgetCut`; `p_b1`, `p_b2` (`Cleap/Tests/Prune.lean`) |
| One credit for a round: fuel at guards and leaves at most the credit | L3, D14 | `searchP_spent_le`; `searchP_slice_zero` |
| No atom guards: `bfs` with no solver work | L23, D37 | `searchP_noAtom`; `bfs_eq_gbfs` |
| The branch record is unchanged; credit rides beside it | D37 (K4) | `PResult`, `pvisit` |
| Pruning saves nodes | L3 | `p_b2_fewer`, `p_wide`, `p_wide_nodes`, `p_b4rev` |
| Credit policy (reserve for leaves), caching the store, refunds | L3, D14 | Open (report §4) |
| Replay across rounds, parallel rounds | D23, L7 | Open: C3c, after a design review |

## 33. Step C3c: rounds and parallel rounds of the pruned search

No TASK brief: the plan is Fable's, recorded in `doc/reports/REPORT-C3c.md`.

| Item | Requirements and decisions | Verified by |
| --- | --- | --- |
| A constrained run returns the last round's self-contained snapshot | D23 | `searchPStages_last`, `searchPStages_first` (`KicsLean/BranchRounds.lean`); `r_b1_last` (`Cleap/Tests/Rounds.lean`) |
| A run of no stages is not exhaustive | D23 | `searchPStages_nil`; `r_nil` |
| Witnesses kept across rounds, tagged by fuel, each present at its fuel | D23, L17 | `searchPStages_witness`, `searchPStages_present`; `r_b9`, `r_b9_stream`, `r_grows` |
| Fuel, nodes and credit grow together | L19, Q18 | `fairPStages`; `r_b6` |
| Solver work over a run is bounded by the credit | L3, D14 | `searchPStages_spent_le`; `r_b6_spent` |
| An exhaustive round covers every later fuel | L4, D23 | `searchP_stable`, `searchP_covers_later`, `searchPStages_complete`; `LawfulBProbe` |
| No candidate equality, suppression or deduplication | D23, D33 | By construction (`searchPStages`) |
| Parallel rounds: credit rides in the nodes, only the node budget is split | D25, L7 | `parP`, `pworkers` (`KicsLean/BranchPar.lean`); `q_b6_credit` (`Cleap/Tests/ParPrune.lean`) |
| Parallel rounds are sound, cover, witness and account as the sequential one | L4, L14, L17, D14 | `parP_valid`, `parP_sound`, `parP_covers`, `parP_witnessed`, `parP_exhaustive`, `parP_spent_le` |
| The merge order is unobservable; tasks equal the model | D25, D33 | `parP_schedule`, `parPTasks_eq`; `q_b6`, `q_b6_rev` |
| A deterministic split can starve a branch: cut, never wrong | D25, L19 | `q_lop_starved`, `q_b6_cut` |

## 34. Step C3d: the `atom!` surface and its source rule

No TASK brief: the plan is Fable's, recorded in `doc/reports/REPORT-C3d.md`.

| Item | Requirements and decisions | Verified by |
| --- | --- | --- |
| An explicit atom form in logic code, read as tokens, no instances consulted | D37, L12 | `atom!` (`Cleap/Meta/Surface.lean`); `rev_same` (`Cleap/Tests/AtomSurface.lean`) |
| The meaning of an atom: true exactly when operands have values and the relation holds; never false | L14, L17, D37 | `linAtom_semA`, `linAtom_ne_false` (`KicsLean/AtomGuard.lean`) |
| Operands read by spine, never narrowed; no fuel | D37, D10 | `N.L.linK`; `between_row`, `pred_row` |
| Evidence for generated code with atoms | L21, D29 | `linAtom_good`, `linAtom_typed`, `linAtom_mono`; the audit (`Cleap/Tests/Audit.lean`) |
| Invalid operands refused at compile time | L12, L14 | `badType`, `badCoef`, `plainLe` (pinned messages) |
| Atoms through pruning, rounds and parallel rounds | D23, D25, D37 | `two_row`, `two_rounds`, `two_par` |
| Private children and private unknowns | L14, D37 | `pred_exact`, `evens_exact`, `dead_row` |
| Atoms in helpers and over parameters get a supply and evidence | L21, D29 | `linAtom_le`, `linAtom_sw`; `bounded_row`, pinned `#logic_evidence` (`Cleap/Tests/AtomSurface.lean`) |
| Source truth rule: an atom over variables derives success when the relation holds of their values | L4, L23, D37 | `Tm.atom`, `Derives.atom`, `Derives.atom_iff` (`Cleap/Source/`) |
| `source%` reads `atom!` over let-bound variables, refuses other operands | L15, D37 | `x1_two`, `nonVar` (pinned message) (`Cleap/Bridge/AtomPaired.lean`) |
| The joint denotation and the joint pairing | L4, L15, D12 | `answersA`, `ensureL_semA` (`KicsLean/AtomGuard.lean`); `SourceLevelA`, `two_paired`, `flipped_unpaired`, `two_exact_all` (`Cleap/Bridge/AtomPaired.lean`) |

## 35. Step N1: generated sort contexts and branch instances

No TASK brief: the plan is Fable's, recorded in `doc/reports/REPORT-N1.md`.

| Item | Requirements and decisions | Verified by |
| --- | --- | --- |
| Astra's two branches exact for every valuation | D37, L14 | `two_exact_all` (`Cleap/Bridge/AtomPaired.lean`) |
| Sorted and branch instances for generated types by transport | J1, D28, D37 | `Transport.termTyping`, `Transport.branchTerm` (`KicsLean/BranchTransport.lean`); `T.L.instTermTyping`, `T.L.instBranchTerm` (`Cleap/Meta/Connect.lean`) |
| A sort context generated for every first-order lifted definition | D28, L14 | `f.ctxR`, `f.ctx` (`Cleap/Meta/Lift.lean`); `rfl` examples, `twice`/`useTwice` (pinned) (`Cleap/Tests/AtomSurface.lean`) |
| The search on the generated type under the generated context; a wrong sort is refused | D28, D37 | `two_row_gen`, `two_row_badType` |
| The joint pairing at the generated type, with the generated context | L4, L15, D12 | `Transport.answersA_iff` (`KicsLean/AtomGuard.lean`); `two_answersA_L`, `two_paired_L` |

## 36. Step N5: parallel rounds with bounded tasks

No TASK brief: the plan is Fable's, recorded in `doc/reports/REPORT-N5.md`.

| Item | Requirements and decisions | Verified by |
| --- | --- | --- |
| A parallel round starts at most `k` tasks, none for workers with no budget | D25, F1 | `taskCount_le`, `taskCount_zero` (`KicsLean/ParallelTasks.lean`); `exhausted`, `bounded` (`Cleap/Tests/ParallelTasks.lean`) |
| The bounded version is the model, so agreement is unchanged | D25 | `parRoundChunked_eq`, `parSearchAtChunked_agrees`; `chunked_rows` |

## 37. Step N3: structural recursion and the checked conditional in the source

No TASK brief: the plan is Fable's, recorded in `doc/reports/REPORT-N3.md`.

| Item | Requirements and decisions | Verified by |
| --- | --- | --- |
| A source recursor that recurses on the value of its argument, with no fuel | L8, L15, D34 | `Tm.recNat`, `Derives.recZero`, `Derives.recSucc`, `recNat_iff` (`Cleap/Source/Semantics.lean`); `Derives.rename_iff` (`Renaming.lean`) |
| `sumTo` in the source: exact observations, no fuel | L4, L15, L17 | `Recursion.sumTo_obs` (`Cleap/Source/Recursion.lean`) |
| `sumTo` paired for every target; the fuel bound only in completeness | L4, L15, D32 | `sumTo_paired`, `sumTo_sound`, `sumTo_complete`, `sumTwo_paired` (`Cleap/Bridge/RecPaired.lean`) |
| A mutant of the recursion step is caught | L15, L22 | `sumToM_obs_one`, `m5` |
| A source rule for the checked conditional, order-free | L8, L15, D35 | `Tm.checked`, `Derives.checked`, `checked_iff`; `afbf_obs`, `twoMinusOne_obs` (`Cleap/Source/Checked.lean`) |
| The callee's argument order is operational: same pairing, different flags | D35 | `d35_order_operational`, `afbf_paired`, `afbF_paired`, `twoMinusOne_paired` (`Cleap/Bridge/CheckedPaired.lean`) |
| The axioms of the source layer stay as pinned (no `propext` from indexed matches) | L13, L20 | `Cleap/Source/Axioms.lean` |

## 38. Step N4: atom pairings from a lemma library

No TASK brief: the plan is Fable's, recorded in `doc/reports/REPORT-N4.md`.

| Item | Requirements and decisions | Verified by |
| --- | --- | --- |
| An approximate-value reading of reference terms, agreeing with the joint semantics | L4, D12, D37 | `pval`, `pval_iff` (`Cleap/Bridge/PVal.lean`) |
| One soundness rule per source former, for the atom fragment | L15, L16, D32, D34 | `Snd.*`, `SndB.atom`, `answersA_sound` (`Cleap/Bridge/PairSound.lean`) |
| Generated matchers read as the reference case function | L9, D34 | `IsCaseL.toRef`, `pval_caseL` |
| Soundness of eight atom programs (shared and repeated operands, `match`, let-bound choice) from the rules alone | L5, L15, L17 | `X_snd`, `X_sound`; `dropped_operand` (`Cleap/Bridge/AtomPairedGen.lean`) |
| Completeness: one rule per source former; a derivation's choices become a sorted root assignment | L4, L15, L16, D12, D28, D32 | `Cmp.*`, `Supp`, `RootsOK`, `wellTyped_val`, `answersA_complete` (`Cleap/Bridge/PairComplete.lean`) |
| The general pairing from the two halves | L4, L5, L15, D37 | `paired_of`; `X_paired` for the eight examples; `two_paired'` (C3d statement), `SourceLevelA.of_ref`, `two_paired_L'` |
| A lifter that drops a repeated operand, or duplicates a let-bound choice, is caught | L5, D1, D11 | `rep1M_unpaired`, `letChoiceM_unpaired` (`Cleap/Bridge/AtomPairedGen.lean`) |

## 39. Step N2: answers over sorted valuations

No TASK brief: the plan is Fable's, after `doc/REVIEW-63-79.md` §1; recorded in `doc/reports/REPORT-N2.md`.

| Item | Requirements and decisions | Verified by |
| --- | --- | --- |
| The sorted relation over an interpretation; the joint relation as an instance | L4, L14, D12, D28 | `answersWith`, `answers` (`KicsLean/Answers.lean`), `answersA_iff_with` (`KicsLean/SortedAnswers.lean`) |
| A coherent valuation repairs to a coherent sorted one | L4, D28 | `repairV`, `coherent_repairV`, `wellTypedValuation_repairV` |
| Typed programs keep their values under the repair, for number and Boolean contexts | L4, D12, D28 | `N.L.sem_repair`, `Bool.L.sem_repair`, `Conserves`, `Transport.conserves` |
| Sorted and raw answers agree on typed programs | L4, L14, D12 | `answers_iff_raw`; `t3`, `t5` (`Cleap/Tests/SortedAnswers.lean`) |
| Sorted and joint answers agree without atoms | L4, D37 | `N.L.answers_iff_answersA`; `t6` |
| An ill-typed context changes the answers; a mixed alias is sorted but not compatible | L4, D28 | `t1`, `t2` |
| The generated `positive` query under its generated context | L4, L17 | `t4` |
| The public denotation is sorted; no data roots means sorted equals raw | L4, L14, D12, D28 | `answers`, `answers.raw`, `answers_iff_raw_of_noData` (`KicsLean/Answers.lean`) |
| `source` is stated over sorted answers under the generated context; the unsorted claim is `sourceRaw` (Tim's decision) | L15, D32, D28 | `SourceLevel`, `SourceLevelRaw`, `SourceLevel.of_raw` (`Cleap/Bridge/Statement.lean`); `statementOf` (`Cleap/Meta/Capability.lean`); `lamQ_true` error and `#logic_outcomes positive` (`Cleap/Bridge/OpenPaired.lean`) |
| The registered `source` results hold over sorted answers | L15, L17, D32 | `e1b_source` … `e5_source`, `c3_source`, `b1`, `b2`, `b3`, `m4_wellTyped` |
| Unification of typed terms emits typed bindings; `&>` preserves typing (N2d) | L4, D28, Y3 | `N.L.unify_typed`, `Bool.L.unify_typed`, `N.L.ensureL_typed` (`KicsLean/SortedUnify.lean`) |
| A query with `=:=` is typed by its generated context and conserves; a wrong context is refused | L4, L14, D28 | `positive_typed`, `t7`, `m1`, `m2` (`Cleap/Tests/SortedAnswers.lean`) |
| Generated typing of plain queries: per-type typing lemmas and `Conserves`, per query `q.typed`, `q.ctx_flat`, `q.wellTyped_iff_raw`; products refused with a reason (N2d stage 1) | L4, L14, L17, D28, D39, TASK-E1 K11 | `TypedShape`, `ensure.L_typed` (`KicsLean/SortedGeneric.lean`); `connectTyping` (`Cleap/Meta/Connect.lean`); `emitTyping`, `#logic_typing` (`Cleap/Meta/Typing.lean`); `t8_anyN`, `t8_positive`, `t8_pickB`, `t9`, M3 pin (`Cleap/Tests/SortedAnswers.lean`) |
| Generated typing of match sites: per-type typing predicate `T.L.TY`, narrowing typed, per site group `u.G.typed`/`u.L.typed`; seven of nine registered `source` queries typed, pair matches refused with a reason (N2d stage 2) | L4, L14, L17, D28, D39, Q24 | `N.L.narrow_typed`, `Bool.L.narrow_typed` (`KicsLean/SortedGeneric.lean`); `tyCommand` (`Cleap/Meta/Connect.lean`); `typedGroup` (`Cleap/Meta/Typing.lean`); `t10`, `m4` (`Cleap/Tests/SortedAnswers.lean`); `#logic_typing` pins (`Cleap/Bridge/Capability.lean`) |
| `source` requires generated typing evidence at registration; `e1p` and `e5` demoted to `sourceRaw` (Tim, 17 December), restored to `source` by step P1.3 (§46) | L15, D32, D39 | `statementOf` (`Cleap/Meta/Capability.lean`); `e1p_sourceRaw`, `e5_sourceRaw` (removed by P1.3), refusal pin (moved to `Cleap/Bridge/PairTypingTests.lean`) |

## 40. Design round after steps C2c, C3a–C3d, S3 and N1–N5 (`doc/REVIEW-63-79.md`) → planned verification

Claude Code recorded the decisions of these steps in `doc/DESIGN.md` (PR 79), with Astra's corrections. This round adds D39 and Q24, and extends D10, D12, D14, D23, D24, D25, D28, D32, D34, D37, D38 and L19. No Lean check was run this round: the claims below that are marked "not run" are Astra's, made without Lean, and are set as tests in the briefs. Step N2a (section 39, PR 82) landed while this round was in review: it proves conservation for contexts of numbers and Booleans, without `=:=`. Sections 41 and 42 are reserved for steps V2 and K1.

| Decision or question | Requirements | Evidence today | Planned |
| --- | --- | --- | --- |
| D39 Public meaning over sorted valuations | L14, L17, L21, L22, L23 | `answersA` requires `WellTypedValuation`; `answers` does not (`Meaning.lean`) | N2 (in progress): the sorted binding relation over a supplied interpretation, the context fixed from the declaration, the public names migrated |
| Q24 Conservation | L14, L17 | `answersSorted_iff_raw` for typed programs over flat contexts (N2a) | N2c: typed bind constraints from `unify`, generated instances; products and Q21 later |
| D28 Generated typedness | L14, L16 | Contexts generated (N1); typedness by hand | N2, with a negative capability report on `twice` and `useTwice` |
| D32 Registration fixes reading, context, encoding, program | L15, L20, L22 | Only the program and the extracted term are fixed (S3) | Step B1, after N2; a public runner that shows refusals and unsupported theory paths |
| D34, D38 Completeness fuel depends on the derivation | L15, L16 | `paired_of` takes completeness at one fuel; recursion paired by hand (N3) | V2: `CmpF`, `paired_ofF`, rules for `recNat`, `checked` and bind guards |
| D38 No mixed histories | L4, L15 | `sumTo` on a parameter only | V2 T2: a choice of two numerals as scrutinee, a step that observes predecessor and result |
| D37 Demand before simplification | L4 | `linK` reads every operand by its spine; the surface case is not run | V2 T1: `0 * x = 0` over a failing `x` |
| D34 `pval` out of exhaustion proofs | L16 | `pval` reads cut and failure alike | V2 F4, as a stop condition |
| L19 Reach, cover, witness | L19 | Reach and cover proved (`searchPStages_complete`); `fairPStages` grows credit; no delivery theorem | K1: delivery along a fixed finite path; `Progress` as a hypothesis; the unknown solver as a control |
| D14 The unit is fuel; leaf reserve | L3 | `searchP_spent_le`; `b6_starved` | K1: `calls` bounded apart; a reserve policy compared with the slice policy |
| D25 Task limit | L10 | `taskCount_le` gives `max k 1`; `parPTasks` spawns per worker | K1: `k = 0` inline; the pruned round chunked |
| D24 Count gate | L18 | Generator check and audit of mentions (C2c) | Kept; replaced only by a theorem from recorded sites to source and computation |
| D10 Surface `=:=` | L22 | Refused outside numbers, Booleans and their transports (PR 63) | Laws per selected unifier before any new connection |

### L23 applied to the decisions this round changes

| Decision | Original assumption | What is known now | Outcome |
| --- | --- | --- | --- |
| D39 (was: Meaning) | Coherent valuations suffice for the binding layer; sorts matter only once atoms decode IDs | The two public meanings differ on atom-free programs, and a client could tell them apart by adding a true constraint | **Revise:** one sorted existential, two readings. Preferred from scratch too. The raw relation stays as a lemma layer |
| D32 registration | Fixing the program and the source term fixes the claim | A proof could choose the reading or the context; a binding proof about a cut could certify a joint request | **Revise:** four things fixed together from the declaration |
| D14 unit | One solver invocation | The proved bound is on fuel; a call can cost none | **Revise:** fuel is the unit, calls counted apart |
| L19 | Growth of every resource gives convergence | With atoms, a witness also needs credit at the leaf and a solver that progresses | **Revise:** three notions, two further obligations kept apart |
| D24 gate | To be replaced by sort contexts after P1 | Sortedness constrains assignments, not origin | **Retain** the audit; the replacement is a provenance theorem |

## 41. Step V2 (TASK-V2.md): pairings for recursion, checked conditionals and `=:=` beside atoms

Complete; `doc/reports/REPORT-V2.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| V2.0: zero coefficient, mixed histories, call-time choice pinned at source and target | L15, L16, D35, D38 | `Cleap/Bridge/V2Regressions.lean` (T1–T3) |
| F1–F3, V1, V2: completeness with fuel chosen per derivation; `pval` monotone; the top theorem; the eight v1 pairings unchanged | L4, L15, D38 | `CmpF`, `Cmp.toF`, `CmpF.mono`, `pval_mono`, `paired_ofF` (`Cleap/Bridge/PairCompleteF.lean`); `Cleap/Bridge/AtomPairedGenF.lean` |
| V3: the recursion rules; the reference recursion (structural on the term, fuel only for narrowing) | L4, L15, D38 | `recG`, `recL`, `Snd.recNat`, `CmpF.recNat`, `recL_mono`, `sel_zero`, `sel_succ` (`Cleap/Bridge/PairRec.lean`) |
| V4 on T2: a recursive query paired from the rules; generated recursions reach the reference by `rfl` | L4, L15, L16, D38 | `IsRecG`, `IsRecL`, `add_toRef`, `mixG_toRef`, `mixQ_paired` (`Cleap/Bridge/PairRecGen.lean`) |
| V7: a step that reuses another branch's recursive result is refuted | L16, D38 | `mixQM_unpaired` |
| V5: the checked conditional's rules in both operational orders, with the same hypotheses; N3's checked examples paired from them | L15, L16, D35 | `known_ok`, `known_val`, `Snd.checked`, `CmpF.checked`, `Snd.checkedR`, `CmpF.checkedR`, `twoMinusOne_pairedA`, `afbf_pairedA`, `afbF_pairedA` (`Cleap/Bridge/PairChecked.lean`) |
| V2.3, F7: bind-guard rules; soundness relativised to well-typed valuations at the top; operands atom-free | L14, L15, D39 | `unify_holeFree`, `unify_noAtom`, `DecOK`, `NatHoles.decOK`, `Snd.unify`, `Snd.unifyR`, `Cmp.unify`, `CmpF.unify`, `CmpF.unifyL`, `answersA_soundT`, `paired_ofFT` (`Cleap/Bridge/PairUnify.lean`) |
| V6, T6: `=:=` beside an atom paired from the rules; its answers pinned | L15, L16 | `t6_paired`, `t6_answers` (`Cleap/Bridge/PairUnifyGen.lean`) |
| V8: dropping the bind guard and keeping the atom is refuted | L16 | `t6M_unpaired` |
| V4 on `sumTo`: a bind guard over a recursion paired from the rules | L4, L15, D38 | `NoAtom.recL`, `sumTwo_pairedA` |
| V2.4, F8: the reader reads a structural recursion on a number as `recNat` and a registered checked conditional as `checked`; refusals named | L15, D32, D35, D38 | `recCallOf`, `checkedOf` (`Cleap/Bridge/Extract.lean`), `CheckedOp` (`Cleap/Bridge/CheckedOp.lean`), `subP_monus`, `subQ_monus` (`Cleap/Bridge/CheckedOps.lean`) |
| T4, T5: the reader's output equals N3's terms; refusals pinned | L15, D32 | `Cleap/Bridge/ExtractRecTests.lean` |

## 42. Step K1 (TASK-K1.md): resource contracts

Complete (K1.0–K1.4); `doc/reports/REPORT-K1.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| K1, K2, K3: credit delivered along a path, from an explicit stage on | L19, D25, C2 | `kept_share_ge`, `CreditPath`, `delivery`, `delivery_stage` (`KicsLean/BranchDelivery.lean`) |
| K6: the call account; a call can cost no fuel | D14, C1 | `searchP_calls_le`, `gbfs_ghost`; `k6_call_no_fuel` (`Cleap/Tests/ResourceContracts.lean`) |
| K4, K5: solver progress as a named hypothesis; the unknown solver as its negative control | L19, C4, C5 | `Progress`, `leafLabel_witnessed`, `witnessed_on_path`, `unknown_unresolved`, `unknown_empty_log` (`KicsLean/SolverProgress.lean`) |
| K8, K9: at most `k` tasks, none for `k = 0`, results equal to the model | D23, Q18, C7, C8 | `taskCount_le_limit` (`KicsLean/ParallelTasks.lean`), `parPChunked_eq`, `pTaskCount_le_limit` (`KicsLean/BranchParTasks.lean`); P4, P5 |
| P3: K3's prediction against the first witnessing stage | L19 | `p3_*` |
| C6, K7: a fee policy as a parameter (a number is the slice policy); the leaf reserve keeps the work account, soundness, coverage and witnesses | D25, L19, C6 | `FeePolicy` (`KicsLean/BranchPrune.lean`), `reserve_keeps`, `reserve_fee_le_slice`, `searchP_reserve_*` (`KicsLean/BranchReserve.lean`) |
| P1, P2: the reserve against the slice on the C3b benchmarks; neither dominates, the slice stays the default | D25, C6 | `p1_*`, `p2_*` (`Cleap/Tests/ReservePolicy.lean`) |

## 43. Type terminology (`doc/TYPE-TERMINOLOGY.md`, PR 88; Tim approved 17 December)

A rename only: CLeaP *type*, *type code* for its representation, Lean *universe* for `Sort u`. No signature changes beyond names; constructor numbering, encodings, search and audit policy unchanged. Module paths are kept (`KicsLean/Sorts.lean`, `SortedModel`, `SortedSearch`, `SortedAnswers`, `SortedUnify`, `SortedGeneric`, `SortedTests`, `SortCounterexample`); historical reports and reviews keep the old names.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Srt` → `TypeCode`, `SortCtx` → `TypingCtx`, `sortOf` → `typeCodeOf`, `hasSort` → `matchesTypeCode`, `Sorted` → `WellTypedValuation`, `SortedTerm` → `TermTyping` (field `srt` → `typeCode`); lemmas renamed by what they establish (`typeCodeOf_arg`, `matchesTypeCode_witness`, `wellTypedValuation_repairV`, `q.wellTyped_iff_raw`, the `Branch.Holds` field `wellTyped`) | L14, D28, D39 | the build; DESIGN L14, D28, D39, `doc/ARCHITECTURE.md` §4, `doc/CHECKS.md` |
| D39 and D28 kept apart: a number and a Boolean both encoded `app 0 []` give a well-typed valuation that satisfies the raw alias, and the map is not compatible; positive control with two numbers sharing a code; the product counterexample still fails compatibility | L14, D28, D39 | `t11_zero_false`, `t11_same_code`, `t11_product` (`Cleap/Tests/SortedAnswers.lean`) |

## 44. Design round after steps N2, V2 and K1 (`doc/REVIEW-81-95.md`) → planned verification

This round adds D40 and Q25, answers Q24 for contexts without product roots, and extends L7, L14, L15, L19, D10, D14, D25, D28, D29, D32, D34, D35, D38, D39 and Q18. The design keeps D39, the raw capability, derivation-dependent fuel and the default slice policy, as the review advises. Three of the review's claims were made without Lean and were run on Lean 4.25.0 at `09eee4e` before they entered the design; all three hold:

- **The malformed-pair example.** Two pair roots aliased, with `ctor 0 0` on the first field of one and `ctor 1 1` on the other: every entry is `Compatible`, a coherent valuation with malformed heads satisfies the bindings, and no coherent well-typed valuation does (`compat`, `coh`, `raw_sat`, `no_typed`; statements in `doc/TASK-P1.md`).
- **The test solver and `Progress`.** `combSolver` answers unknown on the store `x = 4` at every budget, so `¬ Progress combSolver` (statements in `doc/TASK-K2.md`).
- **The audit's axiom walk.** With one memo, walking an inductive type and then its constructor reports no axiom for the constructor, where a fresh walk and `#print axioms` report one (example in `doc/TASK-B1.md`). The review had not established a wrong report; this is one, on a built example. None is known in the repository.

That `statementOf` accepts any declaration named `q.ctx` was confirmed by reading, not run. Sections 45, 46 and 47 are reserved for steps B1, P1 and K2.

| Decision or question | Requirements | Evidence today | Planned |
| --- | --- | --- | --- |
| D32 Capability record; origin of the context | L15, L20, L22 | `statementOf` checks the name `q.ctx` and the type of `q.typed` | B1.2: a record written by the generator; a hand context only by a named route |
| D32 All evidence in the audit | L13, L20 | A registered result reports the pairing theorem alone | B1.3: typing proof, conservation, `Faithful` and `CheckedOp` instances in the profile |
| D32 Reading chosen by the query | L4, L17 | `SourceLevel` is over binding answers; joint pairings unregistered | B1.4: joint when the program can post an atom; `answersA` as `answersWith` at a class-free `semA` |
| D12 Refusal reasons | L17 | A round records refused keys | B1.5: key clash, dead field, wrong type |
| D29 Axiom walk across cycles | L13, L20 | Under-report on a built example (run) | B1.1: one dependency set per cycle; a CI comparison with fresh walks |
| D28, Q24 Scoped conservation for products | L14, L17 | `answers_iff_raw` under `FlatCtx`; the counterexample without scope (run) | P1.0 to P1.2: the example pinned, a repair from the roots, conservation for typed and scoped terms |
| D39 Pair queries back to `source` | L15 | `e1p`, `e5` hold `sourceRaw` | P1.3: typing of pair scrutinees |
| D40 Solver progress | L3, L19, L20 | `Progress` a hypothesis; false for the test solver (run) | K2 A0, A1: the failure pinned; a reference solver with staged progress |
| L19 Local discovery | L19 | Coverage from an exhaustive last round; witnessing given membership | K2 A2: discovery for a finite derivation, and the infinite-sibling example |
| D14 Delivery for capped policies; counters | L3 | `delivery_stage` for the slice; `calls` counts attempts | K2 A3, A4: any capped policy, the backward bound, three counters |
| D25 Prefix cost | L10 | Not measured | K2 A5 |
| D34 `Supp` guard case; V2 record | L15, L16 | No guard case; V4, T4, T5 partly as asked | K2 R1, R2 |
| D38, Q25 Steps that allocate; mutual recursion | L8, L15 | Outside the rule | Open; not planned yet |

### L23 applied to the decisions this round changes

| Decision | Original assumption | What is known now | Outcome |
| --- | --- | --- | --- |
| D40 (was: L19, D14) | Growth of fuel, nodes and credit gives a witness, given a progress hypothesis | The test solver fails the hypothesis; coverage assumes an exhaustive round; the driver passes no fuel to a solver | **Revise:** three theorems, discovery, delivery, progress; a solver takes growing effort as an explicit input. Preferred from scratch too |
| D32 evidence | The registered theorem is the evidence | Typing and instances are checked apart and need not occur in it | **Revise:** a record per query, and the audit over all of it |
| D29 axiom walk | The dependency graph is acyclic outside `unsafe` code | Inductive types and their constructors form cycles; a shared memo can under-report (run) | **Revise:** one set per cycle |
| D28 conservation | Type compatibility of each entry suffices for a well-typed model | With products, field decisions without a parent decision admit a raw witness and no typed one (run) | **Revise:** scope joins the premise. Preferred: one invariant for scope and types |
| D39 | Well-typed public relation, raw capability apart | N2 was needed by a real translation proof (the bind guard beside atoms) | **Retain** |
| D14 default policy | Fixed slice | Neither slice nor reserve dominates (K1) | **Retain** the slice; decline the staged switch |

## 45. Step B1 (TASK-B1.md): the capability record: origin, evidence, reading, refusal reasons

Complete; `doc/reports/REPORT-B1.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| B1.1: the axiom walk caches only results that read no placeholder but their own; one dependency set per cycle in effect | D29, L13, L20, R8 | `axiomsWalk`, `AxiomMemo`; A1 (`Cleap/Tests/AuditCycle.lean`); Q1 `#audit_cycles` (268 constants) in `Cleap/Tests/Audit.lean` |
| B1.2: the origin of the context recorded by the lifter; `source` refused without a generated context, naming the reason | D32, D39, L15, L22, R1, R2 | `ctxOriginExt`, `statementOf`; O1, O2 (`Cleap/Bridge/CapabilityRecordTests.lean`) |
| B1.2: no hand-context route | D32, R3 | Left out (REPORT-B1 F4) |
| B1.3: the evidence of a capability (pairing, `q.typed`, conservation on the raw route, the whole `Faithful` instance, reader instances) and its profile over all of it | D32, L13, L20, R4 | `statementOf` (statement and evidence from one read), `readSource`, `sourceReaderHook`, `instanceConsts`, `evidenceOf`, `registrationExt`, `#logic_record`; E1, E3, `lamQ2_raw` (`Cleap/Bridge/CapabilityRecordTests.lean`), E2 (`Cleap/Tests/CapabilityRecordChecked.lean`) |
| B1.4a: `answersA` as `answersWith` at a class-free joint semantics; the executable one agrees; atom-free programs read the same both ways | D32, L4, L17, R6, R7 | `JointSem`, `answersA_iff_with`, `LawfulJoint`, `Transport.jointSem`, `Transport.lawfulJoint`; Q2, Q3 (`answers_iff_answersA_of_noAtom`, `SourceLevel.iff_joint`, `e5o_joint`) |
| B1.4b: the reading of a query, recorded by the lifter; `source` stated over it; binding statements and `sourceRaw` refused for joint queries | D32, L4, L17, R5 | `readingExt`, `readingOf`, `statementOf`; G1, G2 (`Cleap/Bridge/ReadingTests.lean`), G3 (capability pins) |
| B1.5: a refused key carries its reason (clash, dead field, wrong type), decided where the probe is refused | D12, L17, R9 | `RefusalReason`, `Refusal`, `refusalOf`; Q4 (`refusalOf_*_iff`, `bbfs_refused_reason`, `searchB_refused_reason`, `pvisit_refused_reason`); F1 (`b3_other`, `b10_dead`, `b10_pair`, `f1_bool`); `refused_twice`, `refused_both` |

## 46. Step P1 (TASK-P1.md): products: scoped conservation, pair typing, `e1p` and `e5` back to `source`

Complete through P1.4 (P1.5 optional, not reached); `doc/reports/REPORT-P1.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| P1.0: products need scope: the malformed-pair map (X1), the positive control (C1), one root opened (C2), an unused pair root (C3), why liveness | D28, S1, Astra §4 | `Cleap/Tests/ScopedProducts.lean` |
| P1.1: the product repair from the roots, coherent and well-typed in every context (X2) | S2, S3 | `TypeCode.repairT`, `repairT`, `coherent_repairT`, `wellTypedValuation_repairT`, `wellTyped_ofRootsT` (`KicsLean/ScopedRepair.lean`) |
| P1.1: what the repair keeps, at live IDs (X3) | S4 | `Live`, `LiveScope`, `InScope.live`, `repairT_live`, `repairT_fix`, `ctorIs_repairT`, `alias_repairT`; `live_lost_repairT` |
| P1.2: scoped conservation, no `FlatCtx` (X4); why the flat theorem is not the special case (X5) | D28, S1, S4, S5 | `N.L.sem_repairT`, `Bool.L.sem_repairT`, `ConservesScoped`, `Transport.conservesScoped`, `TypedScoped`, `wellTyped_success_scoped`, `answers_iff_raw_scoped`; `second_iff_raw`, `c1_repaired`, `c3_repaired`, `x1_repaired_unsat` (`Cleap/Tests/ScopedConservation.lean`) |
| P1.3: typing of pair scrutinees: the product table with the lifted `Prod`, the generator's pair hypotheses, groups over different scrutinee types | Q24, S6, D39 | `ensureProdTable`, `Prod.L.TY`, `Prod.L.narrow_typed`, `Prod.L.hole_TY` (`Cleap/Meta/Connect.lean`); `hypOf?`, `typedGroup` (`Cleap/Meta/Typing.lean`) |
| P1.3: `e1p` and `e5` back to `source` with generated typing (X6, C4); D39 refusal pinned on a query with the generator off | D39, L15 | `e1p_source`, `e5_source` (`Cleap/Bridge/Capability.lean`); `#logic_record e1p`, `e5r_true` refusal, nested-pair control `e5n` (`Cleap/Bridge/PairTypingTests.lean`); `cleap.typing` |
| P1.4: the joint relation of `t6` over both IDs (X7), paired with the pair-valued source; the mutant with the same projection (C5) | L4, L17 | `JointOn`, `t6_semA`, `t6_joint`, `t6pS`, `t6p_obs`, `t6_joint_paired`, `t6M2_answers`, `t6M2_joint`, `t6M2_unpaired` (`Cleap/Bridge/T6Joint.lean`) |

## 47. Step K2 (TASK-K2.md): local discovery, a solver that makes progress, the counters

Complete except the optional A6; `doc/reports/REPORT-K2.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| H1: the test solver fails `Progress` on `x = 4`, pinned beside the unknown-solver control | D40, L19 | `not_progress`, `solve_x4` (`Cleap/Tests/SolverProgress.lean`) |
| H2: a reference solver, one split or one point per unit of fuel, sound through the driver, with the staged law | D40, L19, W2, W3 | `refSolverC`, `refSolverC_staged`, `refSolverC_sound`, `ref_explore` (`KicsLean/RefSolver.lean`); Y1 |
| H3: no fixed radius meets `Progress`; the stage supplies the radius | D40, W1 | `refSolverC_not_progress` |
| Y2: the C3b rows with the reference solver and a closer | D40, L19 | `y2_rows`, `y2_b2_open` |
| H4: local discovery: a joint derivation is answered by every round with node budget `width A d`, with a credit path to its leaf; no exhaustive round assumed | L19, Q20, W4 | `local_discovery`, `gbfs_levels_state`, `JDerivation.mono` (`KicsLean/LocalDiscovery.lean`) |
| H5: discovery, delivery and the staged law combined: a witnessed candidate from an explicit stage, no progress hypothesis | L19, D14, D40, W5, W6 | `witnessed_of_derivation` |
| H6: an infinite sibling: no exhaustive round, the shallow solution witnessed from stage 8 | L19, D40 | `not_exhaustive_of_cutPath`; `sib_never_exhaustive`, `sib_witnessed`, `sib_stages` (`Cleap/Tests/LocalDiscovery.lean`) |
| H7: delivery for every policy with a uniform charge cap; a policy without a cap starves its leaves | D14, D25, W7 | `deliveryP`, `reserve_capped`, `whole_kept_zero` (`KicsLean/DeliveryPolicy.lean`); `whole_starves` (`Cleap/Tests/DeliveryPolicy.lean`) |
| H8: the backward requirement along a known path suffices and is at most the forward bound | D14, W8 | `backward_sufficient`, `reqBack_le_forward`, `backward_two_binary`; `tb_bounds`, `tb_39`, `tb_least` |
| H9: check attempts, solver invocations and fuel allocated named apart; invocations ≤ attempts | D14, W9 | `invocations`, `invocations_le_attempts` (`KicsLean/Counters.lean`); `h9_attempt_without_invocation`, `h9_b6` (`Cleap/Tests/Counters.lean`) |
| H10, Y3: least slice credit for `b6` is 12, every smaller credit checked | D25, W10 | `p1_slice_below_11`, `p1_slice_least`, `p1_reserve_from_2` |
| Y4: the prefix of a pruned parallel round binds each level once; probes, store builds and solver calls counted in compiled code against the logical counts | D14, D25, W9 | `gprefix`, `gprefix_level` (`KicsLean/BranchPar.lean`); `BenchY4.lean`, `scripts/bench-y4.sh`; REPORT-K2 §3 |
| H11: `Supp.guard`: a guarded term reads the roots of its constraint (bindings, alias targets, atom IDs) and of its continuation; a guard inside a let-bound term paired | W12, D34, F7 (REVIEW-81-95) | `csupp`, `Supp.guard`, `truth_agree`, `satB_agree` (`Cleap/Bridge/PairComplete.lean`); `letGuard_paired` (`Cleap/Bridge/GuardSupp.lean`) |
| H12, H13: `sumTo`'s body at a choice of two targets, paired from the rules at the reader's own term of the declaration | D34, D38, V4, T4 (REVIEW-81-95) | `sumChoice_paired`, `sumChoice_source` (`Cleap/Bridge/SumChoice.lean`) |
| Y6: a recursion whose single scrutinee is a pair is refused, pinned | T5, L3, D3 | `pairRec` (`Cleap/Bridge/ExtractRecTests.lean`) |

## 48. After Astra's review of K2 (`doc/REVIEW-K2-DESIGN.md`, L24; Tim accepted 17 December)

In progress; `doc/reports/REPORT-K2.md` §4.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| W8: the backward bound on edges that differ, each bounded by the same maxima, never exceeds the forward bound | L19, D14, W8 | `EdgesLe`, `reqBack_mono`, `reqBack_le_forward_of_le` (`KicsLean/DeliveryPolicy.lean`); `tb_le_forward` (`Cleap/Tests/DeliveryPolicy.lean`) |
| W7: a uniform cap is sufficient for delivery, not necessary: the halving policy delivers with `2 L` and has no cap; the parity policy has no threshold though its residual is unbounded; no `DeliveryBound` interface until a client computes one | L24, L13, D25 | `FeePolicy.keeps`, `capped_keeps`, `half_keeps`, `half_not_capped`, `whole_keeps`, `parity_no_threshold`, `parity_unbounded`; `keeps_rows` |
| W1: the scheduler picks the solver's stage; the schedule radius `j`, credit and nodes `2 ^ j` eventually witnesses every derivation whose leaf store is exact and has a model | D40, L19, L24 | `pow_dominates`, `schedule_witnessed` (`KicsLean/Schedule.lean`); `sib_schedule` (`Cleap/Tests/LocalDiscovery.lean`) |
| W8: the prediction starts from a joint derivation with its edges, not from a path of the pruned tree; `reqBack` of its edges is sufficient credit for any policy and solver | L19, D14, W8 | `JEdges`, `JPath.toJEdges`, `JEdges.toEdgePath`, `predicted_delivery`, `predicted_delivery_capped` (`KicsLean/Prediction.lean`); `sib_predicted`, `sib_predicted_forward`, `sib_credit_rows` (`Cleap/Tests/Prediction.lean`) |
| H13 (rule half): a parameterised declaration pairs open, over a typed environment, with support and freshness side conditions; a call instantiates it by `let`; the `(k, x)` regression shows the choice shared in source and target | L17, D34, W12, H13 | `sumToOpen`, `sumTo_open_snd`, `sumTo_open_cmpF`, `sumToCall_paired`, `sumToCall_paired_reader`, `kx_obs_five`, `kFixed_not_obs`, `indep_obs`, `kxT_rows`, `kFixedT_rows`, `indepT_rows` (`Cleap/Bridge/SumToOpen.lean`) |
| H13 (reader half): `source%` reads a parameterised declaration open in its parameters; recursions and function parameters stay refused; queries stay closed | L17, D34, H13 | `ofDeclOpenWith` (`Cleap/Bridge/Extract.lean`); `x_force_open` (`Cleap/Bridge/ExtractTests.lean`); `twice` refusal (`Cleap/Bridge/ExtractRecTests.lean`); `sumTo_source`, `sumToCall_paired_source` (`Cleap/Bridge/SumToOpen.lean`) |

## 49. Design round after steps B1, K2 and P1.0–P1.2 (`doc/REVIEW-107-116.md`) → planned verification

This round ports L24 into the design doc, adds Q26, answers Q24 for typed and scoped binding terms, and extends L19, D12, D14, D28, D29, D32, D34, D36, D38, D39, D40 and Q20. No Lean was run this round. Three of the review's claims about code were confirmed by reading `main` at `0328e05`: the runner takes one solver for every stage and its stages have no index (`KicsLean/BranchRounds.lean`); `searchP_witnessed` drops the model its label carries; and the messages for a missing context or typing proof recommend `sourceRaw` whatever the reading, while a missing reading is treated as binding when a statement is built (`Cleap/Meta/Capability.lean`). Section 46 stays reserved for step P1; sections 50 and 51 are reserved for steps U1 and B2.

| Decision or question | Requirements | Evidence today | Planned |
| --- | --- | --- | --- |
| D40 The schedule selects the solver's stage | L3, L19, L24 | `schedule_witnessed` for one term; the runner takes one solver | U1.1: indexed rounds, the fixed solver as the constant case |
| L19 A theorem about a run | L19 | A threshold per term; program fuel grows in the runner | U1.2, U1.3: one derivation carried through refinement, one threshold, the witness stream; Z1 as the acceptance test, Z2 as the control |
| Q20 Branching for a run | L19 | `BBranching` per term, a hypothesis | U1: one bound common to the refinements; weakening to visited prefixes later |
| D36 The returned model | L17, L18 | `searchP_witnessed` gives presence; the model is dropped | U1.4: agreement of the model with the valuation on listed columns; a two-model control |
| Q26 From a source answer to a derivation | L15, L19 | Open | Not planned yet; after U1 |
| D32 Fallback advice; missing reading | L20, L22 | Messages recommend `sourceRaw` to joint queries; missing reading read as binding | B2.1, B2.2 |
| D34 The reading of a call | L15, L16 | `source%` reads declarations open; a call of a non-recursive declaration is outside | B2.4: arguments bound once, in context order; two mutants |
| D28, Q24 Scoped conservation | L14, L17 | Proved for typed, scoped binding terms with instances (P1.1, P1.2) | P1.3 to P1.5 (in progress): pair scrutinees, the joint `t6`, a free product root with generated scope |
| D14 Delivery without a cap | L3, L24 | Caps sufficient, not necessary (pins) | Deferred until a client computes a budget for an uncapped policy |
| D29 Axiom walk | L13, L20 | Fixed in B1.1; no pin moved; CI compares with fresh walks | None |
| D12 Refusal reasons | L17 | Built in B1.5, one reason per occurrence | None |

### L23 applied to the decisions this round changes

| Decision | Original assumption | What is known now | Outcome |
| --- | --- | --- | --- |
| D40 the runner | One solver serves every round; growth of credit is enough | A staged solver needs its stage from the schedule; a fixed radius never reaches a model outside its box | **Revise:** rounds are indexed and the schedule selects the solver. Preferred from scratch too; the fixed solver is the constant case |
| L19 | A theorem per term describes what a run finds | The runner changes the term at every stage; a threshold per fuel gives none for the run | **Revise:** the run theorem carries one derivation through refinement |
| D36 | Presence is what a witness is for | A client that shows bindings, and a capsule that projects, need the model tied to the valuation | **Revise:** a corollary beside the presence theorem |
| D14 cap | A cap belongs in the contract of a fee policy (REPORT-K2) | The half-share policy delivers with no cap (L24) | **Retain** the cap as sufficient and optional |
| D32 hand context | A hand route might be stated simply | There is no specification of "the" context apart from the lifter's walk | **Close** the route |

## 50. Step U1 (TASK-U1.md): a theorem about a run: indexed rounds, one derivation, the returned model

Complete (U1.0 to U1.5); `doc/reports/REPORT-U1-run.md`. One hypothesis of N3 is not discharged for a generated query: the common branching bound (REPORT-U1-run F3).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| U1.0: the fixed-radius control, for every credit: a reference solver of radius `r` returns only models in `[-r, r]` (Z2); an unbuilt store is unresolved at every credit, a pair-typed atom refused with its reason (Z3) | D40, L19, I9 | `solveW_model_proposed`, `refSolverC_model_le`, `leafLabel_unbuilt` (`KicsLean/IndexedRounds.lean`); `z2_label`, `z2_unwitnessed`, `z2_stream` (`Cleap/Tests/IndexedRounds.lean`); `z3_rounds`, `z3_label` (`Cleap/Tests/RunTheorem.lean`) |
| U1.1: indexed rounds, the schedule selects the solver; the fixed solver is the constant case (N1); the stream tags index and fuel (Z4) | D40, I1, I2, I3 | `ISchedule`, `refSchedule`, `IRounds`, `searchIStages`, `searchIStages_const`, `searchIStages_witness`, `searchIStages_present`; `z4_stream`, `z4_forget` |
| U1.2: the threshold without a term (N2); the run theorem, one derivation carried through refinement (N3); a growing sibling (Z1) and `sib` (Z6) | L19, Q20, L24, I4, I5, I6 | `schedule_threshold` (`KicsLean/Schedule.lean`); `JDerivation.refine`, `run_witnessed`; `z_run`, `z_stages`, `z_branching`; `sib_run` |
| U1.3: the witness stream, stopping off (N4) and on (N5, Z5) | L19, I7 | `run_stream`, `run_stream_stop`, `searchIStages_of_round`, `searchIStages_of_round_stop`, `searchIStages_last`; `sib_stream`, `z_stream_8`, `z5_run` |
| U1.4: the returned model (N6); the two-model control (N7) | D36, L17, I8 | `ModelCert`, `branch_witnessed_model`, `searchP_witnessed_model`; `two_certificate` |
| U1.5: a generated query with an atom and a recursive sibling (Z7) | L19, L15 | `z7_run` (branching bound a hypothesis), `z7_typed` (by hand), `instLawfulBProbeN` (by hand), `z7_stages` (`Cleap/Tests/RunGenerated.lean`) |

## 51. Step B2 (TASK-B2.md): the record's diagnostics; the reading of an ordinary call

Complete; `doc/reports/REPORT-B2.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| B2.1: the fallback advice follows the reading: `sourceRaw` recommended only to binding queries; a joint query told the missing evidence and that there is no raw fallback (M1) | D32, L20, L22 | `fallbackText`, `statementOf` (`Cleap/Meta/Capability.lean`); J1 `jq1`, J2 `jq2`, J3 `bq1`, `bq2` (`Cleap/Bridge/ReadingDiagnosticsTests.lean`) |
| B2.1: a reading is reported as "may post an atom", and a callee with no record is named as such (M2) | D32, L20 | `viaText`, `readingText`; J4 `uq`, `unreach`; `ReadingTests` pins |
| B2.2: a claim stated as the query's own reading requires a recorded reading; `paired` stays, labelled a supplied specification (M3) | D32, L20, L22 | `noReadingMsg`, `statementOf`, `#logic_record`; J5 `hq` (`Cleap/Bridge/MissingReadingTests.lean`), before-state in its module doc |
| B2.3: the open pairing of `sumTo` on the migration list | L13, A1 V6 | `scripts/check-classical.sh` (J6) |
| B2.4: a call of a non-recursive `@[logic]` declaration read as its arguments bound once, in context order (M4); higher-order arguments, unsaturated applications and unreadable callees refused (M5) | D34, L15, L16 | `callOf` (`Cleap/Bridge/Extract.lean`); D1 `call1_reads`, `call2_reads`; J7 `sumToCall_reads`; J8 `callHof`, `unsatApp`, `callLamBody` (`Cleap/Bridge/CallReading.lean`); `callsOther` (`ExtractTests`) |
| B2.4: a call's pairing from the callee's open pairing; distinguishable arguments; one choice used twice; two independent mutants | D34, L4, L15 | D2 `f2_open_snd`, `f2_open_cmpF`, `call2_paired`, `call2_obs`; D3 `call1_obs`; D4 `call2Rev_caught`, `call1Dup_caught`, `mutants_independent`; `callKonst_obs` |

## 52. Design round after steps B2, P1.3–P1.4 and U1 (`doc/REVIEW-B2-P1-U1.md`) → planned verification

This round restates Q26 as coverage of a solution, retires the superseded open statements of L19, D32, D34, D36 and D40, and extends L15, D28, D34, D36, D39, D40, Q20 and Q24. One of the review's claims was tested in Lean 4.25.0 at `468329d`: over two number roots and their fields to depth two, with zero, successor and alias decisions, 219 maps are scoped and compatible, and with every list of scoped number IDs as columns `exactOK` holds in all 3,896 cases; no acyclicity was asked, so alias cycles are included. That is evidence for the conjecture that a valid branch admits its exact store, not a proof. Two claims were confirmed by reading: `closed_no_truth` already builds the model that the run theorem takes as a premise, and `CmpF.let_` takes the bound term's completeness at one target with no fuel. Sections 53, 54 and 55 are reserved for steps S4, V3 and P2.

| Decision or question | Requirements | Evidence today | Planned |
| --- | --- | --- | --- |
| Q26 Coverage of a source solution | L15, L19 | The run theorem starts from a derivation; `z7` takes its valuation from a search that succeeded. Goodness and typing don't exclude a key clash: two different true atoms under one key give a value under `semA` and no candidate (run; found by Codex on PR 125) | S4 Q1, Q2: derivation from semantic success for key-consistent terms (no refusal, a measure that ends the path), then `t6` at `(1, 0)` and `(2, 1)` from the source |
| D40 The model premise | L19, L24 | A premise of `run_witnessed`; built inside `closed_no_truth` | S4 A1: a positive lemma and corollaries without the premise |
| D36 The store for a valid branch | L14, L19 | A premise; 3,896 cases, none fails (run) | S4 A2: `Valid → exactStore ≠ none`; an unsatisfiable control and a non-valid control |
| Q20 Generated bound on alternatives | L19 | `z7_run` takes `BBranching … 2` as a hypothesis | S4 A3: a bound from the generator's walk, one generic lemma to `BBranching` |
| D39 Generator emissions | L14, L16 | `LawfulBProbe` and atom typing by hand | S4 A4 |
| Q26 The empty log | L19 | N3 to N5 need a non-empty log | S4 Q3: a plain alternative beside a constrained one |
| D36 Certificate for a stream entry | L17, L18 | `ModelCert` for one round | S4 Q4: one valuation for certificate and instance |
| D36 Projection for a capsule | L17, L18 | None | After S4: both directions of existential projection; explicit output order through `envOf` |
| D34 `let` over a refining bound term | L15, L16 | `CmpF.let_` takes `Cmp` for the bound term | V3.1, V3.2: the rule, `add a (add b b)`, an exposed choice, an unforced argument |
| D34 Observing a choice | L15, L17 | `kxT` checked by search rows; a choice ID is not a number | V3.4: the shared target and the result under one valuation; alternatives exchanged |
| D28 One owner for the product lift | L16 | Two modules that derive `Prod.L` can't be imported together | P2.1: a canonical module, the diamond test |
| Q24 A free pair root with a scalar result | L14, L17 | Typed, not conserving | P2.2: scope from goodness, or a direct proof |
| D39 `cleap.typing` | L20 | A generation switch | P2.3: three diagnostics |
| D32 Missing reading | L20 | Refused; unreachable for lifted queries (B2) | None |

### L23 applied to the decisions this round changes

| Decision | Original assumption | What is known now | Outcome |
| --- | --- | --- | --- |
| Q26 | Discovery means a witness for every source answer | A witnessed candidate can cover a solution it never prints; enumeration is another property | **Revise:** coverage under one valuation, with a certificate for what is shown; enumeration left to its own specification |
| D40 model premise | A model of the leaf's store is separate evidence | The derivation's valuation already is one | **Revise:** drop it in a corollary; keep the parameterised form |
| D36 unbuilt store | A leaf may lack a store, and is then unresolved | No valid branch is known to lack one (run, 3,896 cases) | **Revise** once proved: an invariant violation with a defensive reason, not a normal outcome |
| D34 `let` | The bound term has one target | A recursion's result depends on fuel; taking the larger fuel doesn't compose | **Revise:** a second rule over a refining family, beside the cheaper one |
| D28 product lift | Each user module derives `Prod.L` | Two such modules clash at an import | **Revise:** one owner |
| D28 scope rule | A field is in scope under a decision on its own parent | Sufficient, not necessary (the consistent alias example) | **Retain** the stricter rule |


## 53. Step S4 (TASK-S4.md): from a source answer to a run; the premises discharged; Q26 for `t6`

Complete (A1 to Q4); `doc/reports/REPORT-S4.md`. E8 and E9 carry a fourth premise, root references of atoms (REPORT-S4 F1); K4 and K7 corrected by evidence (F5, F7).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| A1: the derivation's valuation is a model of the leaf's store; the run corollaries without the model premise (E1) | D40, L19, L24 | `holds_store_model`, `run_witnessed_noModel`, `run_stream_noModel` (`KicsLean/StoreBuilt.lean`) |
| A2: the store theorem, no acyclicity needed (E2, E3); the run with neither premise (E4); K1 to K3 | D36, L14, L19 | `itr_nat`, `Linear.exactStore_of_valid`, `run_witnessed_valid`, `run_stream_valid`, `run_stream_stop_valid`; `Cleap/Tests/StoreBuilt.lean` |
| A3: a bound on alternatives gives `BBranching` (E5); the bound generated by the walk (`#logic_alts`); `z7_run` with no hypothesis (E6); K4 at 2 generated, 3 by hand | Q20, L19 | `AltShape`, `LawfulAlts`, `bbranching_of_aw`, `bbranching_all` (`KicsLean/AltBound.lean`); `Cleap/Meta/Alts.lean`, `connectAlts`; `z7_run`, `z7_run_valid`; `Cleap/Tests/AltBound.lean` |
| A4: `LawfulBProbe` emitted by transport; atoms typed by the walk (E7) | D39, L14, L16 | `instLawfulBProbe` (`connectAlts`), `linAtom_typed'`, `OpsTyped` (`Cleap/PreludeTyping.lean`); `Cleap/Bridge/GeneratedEvidenceTests.lean` |
| Q1: no refusal on a holding path (E8); a finite joint derivation from semantic success (E9), with key consistency per path and root references; the measure over a finite universe of decisions and posts; the syntactic sufficient form; K8, K9 | Q26, L15, L19 | `KeyCons`, `RootRefs`, `DemandBound`, `no_refusal`, `derive_aux`, `derivation_of_semA`, `KeysOK`, `N.L.guards`, `N.L.keyCons_of_guards`, `N.L.rootRefs_of_guards` (`KicsLean/Derive.lean`); `Cleap/Tests/Derive.lean` |
| Q2: Q26 for `t6` at `(1, 0)` and `(2, 1)` from the source (E10), stopping on (E11); the rounds and the mutant (K5); the certificate (K6) | Q26, L15, L17, L19 | `t6_derivation`, `t6_q26`, `t6_q26_10`, `t6_q26_21`, `t6_q26_stop`, `t6_stages`, `t6M2_not_covered`, `t6_cert` (`Cleap/Bridge/T6Run.lean`) |
| Q3: the empty log witnessed without the solver (T11); the run with no log premise; a plain and a constrained answer (E12); K7 with and without a closer | Q26, L19, D40 | `witnessed_of_derivation_empty`, `run_witnessed_empty`, `run_witnessed_any`, `run_stream_any`, `run_stream_stop_any`; `e12_plain`, `e12_constrained`, `k7_plain`, `k7_stages`, `k7_stages_noCloser` (`Cleap/Tests/EmptyLog.lean`) |
| Q4: one valuation certifies a stream entry's model and gives its instance (E13) | D36, L17, L18 | `searchIStages_cert`, `witnessed_empty_model`; `t6_streamCert`, `e12_cert` |
| The new modules on the migration list | L13, A1 V6 | `scripts/check-classical.sh` |

## 54. Step V3 (TASK-V3.md): a `let` rule for a bound term that depends on fuel; observing a choice

Complete; `doc/reports/REPORT-V3.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| V3.0: the reading of `add a (add b b)` as a `let`; over an unknown no single fuel serves the bound recursion, so the cheaper rule can't pair it | D34, D38, L15 | `call3_reads`, `addR_hole_total`, `bound_not_cmp` (`Cleap/Bridge/LetFuelCall.lean`) |
| V3.1: the refining `let` rule (Y1–Y3), its comparison and sufficient condition, the constant case equal to `CmpF.let_` (G1); soundness per fuel (G2) | D34, L15, L16, L24 | `CmpF.letF`, `LetCmp`, `LetCmp.of_mono`, `BodyMono`, `CmpF.let_ofF`, `CmpF.let_ofF_eq`, `Snd.letF` (`Cleap/Bridge/PairLetF.lean`) |
| V3.1: a body that never demands its variable, with no premise on the argument (Y4, Y5) | D34, L15 | `Demandless`, `CmpF.letDrop`, `Snd.letDrop` |
| V3.1: monotonicity of the reference recursion in its scrutinee, which the comparison needs when the bound term is the scrutinee | D38, L24 | `recG_mono_arg`, `recL_mono_arg`, `addR_mono₂`, `addR_refines` |
| V3.2: `add a (add b b)` paired (G3); the bound recursion evaluated twice with a choice inside is not (G4); a later approximation exposes more, one shared value (R1); an unforced argument that fails or never ends (R2) | D34, L4, L15 | `call3_paired`; `call4_paired`, `call4_not_obs_odd`, `call4M_unpaired`; `call5_bound_exposes`, `call5_paired`, `call5_obs`, `call5_no_two`; `loop_bound_unfinished`, `loopArg_paired`, `callKonst_paired` |
| V3.3: an argument carrying an atom, ignored and demanded twice (G5) | D34, L15 | `atomArg_paired`, `atomT_fuel`, `atomDbl_paired` |
| V3.4: `kx` observed through the shared target for `k` and the call's result under one valuation (G6); unchanged by exchanging the alternatives (G7); a branch-number reading changes (R5) | D34, L15, L17 | `Joint`, `joint_iff`, `kx_joint`, `kxSw_joint`, `kx_joint_swap`, `BranchJoint`, `branch_reading_changes` (`Cleap/Bridge/KxChoice.lean`) |
| The new modules on the migration list | L13, A1 V6 | `scripts/check-classical.sh` |

## 55. Step P2 (TASK-P2.md): one owner for the product lift; conservation for a free pair root

Complete; `doc/reports/REPORT-P2.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| P2.0: the import clash of two modules that each derived `Prod.L`, pinned | O3, separate compilation | REPORT-P2 §1 (the error text at `7b9bcd6`) |
| P2.1: one owner of the product lift and its typing table, as ordinary source; `Cleap` imports it (L1) | O1, Q24, D39 | `Cleap/Std/Prod.lean` (`Prod.L.TY`, `Prod.L.narrow_typed`, `Prod.L.hole_TY`) |
| P2.1: `deriving Lifted` for `Prod` outside the owner refused, naming the owner (H3) | O2 | `liftOwners`, `moduleOf?`, `checkLiftOwner` (`Cleap/Meta/Connect.lean`); `Cleap/Bridge/ProdDiamond.lean`, `ProdNoOwner.lean` |
| P2.1: the diamond: two legs over `Bit` and `N` pairs, a join importing both, one set of declarations, a leg's lemma used in the join (H1, H2) | O3 | `ProdLegA.lean`, `ProdLegB.lean`, `prodModules`, `pairTY_here` (`ProdDiamond.lean`) |
| P2.2: the scope table of pairs and the walker's lemmas; holes scoped generically, with an instance per connected type | O4, O5, G10 | `Prod.L.SW`, `Prod.L.SW.weaken`, `Prod.L.instScopeShape`, `Prod.L.mk_good`, `Prod.L.hole_good`, `Prod.L.narrow_good` (`Cleap/Std/Prod.lean`); `Cleap.HoleSW` (`Cleap/Std/HoleSW.lean`); `T.L.instHoleSW` (`connectGoodness`) |
| P2.2: goodness of match sites on pairs | O4, G9, G10 | `isGoodPair`, `isGoodType`, `scrutSW` (`Cleap/Meta/Goodness.lean`) |
| P2.2: scoped conservation emitted when the context is not flat and the query is good; `ConservesScoped` by transport for connected types (L2, L3, H4) | O4, D28, L14, L16 | `emitTyping` (`Cleap/Meta/Typing.lean`), `T.L.instConservesScoped` (`connectTyping`); `firstFree`, `linkedFree` (`Cleap/Bridge/PairTypingTests.lean`) |
| P2.3: the source of typing evidence: generated, by hand (fixed statement checked), another statement, absent with a reason; `#logic_typing` and the refusal of `source` read it (H5, H6) | O6, D39 | `fixedTypedStmt`, `TypingSource`, `typingSource`, `elabLogicTyping` (`Typing.lean`); `statementOf` (`Cleap/Meta/Capability.lean`); `Cleap/Bridge/TypingSourceTests.lean` |
| The new modules on the migration list | L13, A1 V6 | `scripts/check-classical.sh` |

## 56. Design round after steps V3, S4 and P2 (`doc/REVIEW-V3-S4-P2.md`) → planned verification

This round marks Q26 proved for one query and keeps the general fragment open, adds D41 (certification and coverage as two claims; the observation of several values) and D42 (one owner per lifted type), retires the superseded statements of L19, D28, D34, D36, D39 and Q24, and extends D38, D40, Q20, Q25 and Q26. Evidence is now sorted into three kinds, which the tables below keep apart: universal theorems, theorems about one query, and finite tables of rounds.

Two claims were run on Lean 4.25.0 at `4cdb4e6` before they entered the design.

- **Crossed bounds don't show a contradiction.** At radius 3 the store `x = 5` has `lo = 5`, `hi = 4` and the model `[5]`; `x ≥ 0` with `x + 1 = 0` has `lo = 0`, `hi = -1` and none (`doc/TASK-K3.md`).
- **Generated code posts on fields.** For `predQ` (match a free number, pass the predecessor to a helper with `atom!(n ≤ 2)`), `searchP` returns two candidates and no refusal, exhaustive; the constrained one logs the column `arg 0 (prog [0])`, which fails `rootOK`, and is witnessed with `[0]`. `#logic_typing predQ` declines it at the match site (`doc/TASK-S5.md`). The review had not established such a query; REPORT-S4 F1 says the lifter emits atoms only over root holes.

One claim was confirmed by reading: a scope entry records the parent and its arity and not the constructor index. A full build did not complete here for lack of memory (`Cleap.Tests.ExactStore`), so nothing else was run. Sections 57 to 60 are reserved for steps S5, B3, P3 and K3.

| Decision or question | Requirements | Evidence today | Planned |
| --- | --- | --- | --- |
| Q26 for a query whose fuel depends on the observation | L15, L19 | `t6` and `e12` (per-query theorems), with key and reference checks evaluated at fuel 0 | S5.4, S5.5: `call5` for every observation, a guarded variant beside a plain alternative, `predQ` |
| D41 Reference premise | L19, L24 | `RootRefs`, roots only; `predQ` posts on a field and is searched (run) | S5.1: `refsOK` at the posting branch, generated; `RootRefs` kept as a lemma |
| D41 Pathwise key consistency | L19 | `KeyCons` as a premise; `KeysOK` evaluated at one fuel | S5.2: generated at every fuel; a term that fails `KeysOK` and has the pathwise proof |
| D41 Demand bound | L19 | Two hand instances; none for Booleans | S5.3: emitted per connection |
| D38 Monotonicity in the scrutinee | L8, L16 | `recL_mono_arg`, by hand | S5 (A8): generated with `StepMono` |
| D41 Two registered claims | L15, L20, L22 | Theorems for `t6`; no statement in the record | B3.1, B3.2: fixed statements, hand evidence accepted, the combined claim derived |
| Q26 Direct exclusion for `t6` | L17 | A certificate check on two completions of `(2, 0)` | B3.3: no candidate at any stage holds at `(2, 0)` |
| D39 One typing statement | L20 | Diagnostic and registration build it separately | B3.4 |
| Q24 Free pair root iterates and is bounded | L14, L16 | Typed, good, conserving (P2); no order, no bound lemmas | P3.1 to P3.3 |
| D41 The observation of a pair | L17, L18 | `JointOn` for one scalar program; no semantics for a pair result | P3.4: source tests (diagonal, four pairs, partial pair) and the joint instance lemma on a hand-built product |
| D40 Interval closer | L3, L19 | Unsatisfiable leaf closed only with a supplied closer; K7 as finite tables | K3: two-atom combinations through `checkClose`; `x = 5` as the control |
| D42 Owners beyond `Prod` | L16 | `Prod` only | Not planned yet; `Bool` first |
| D28, Q21 Constructor evidence for sums | L14 | A scope entry has parent and arity only (read) | Not planned yet; needed for field atoms on sums |
| Q25 Allocation in recursive steps | L8, L15 | Outside the rules; specified in Q25 | After S5 |
| D36 Projection for a capsule | L17, L18 | `searchIStages_cert` for log columns | After S5 and B3 |

### L23 applied to the decisions this round changes

| Decision | Original assumption | What is known now | Outcome |
| --- | --- | --- | --- |
| D41 (was: Q26, D32) | One guarantee for a run, registered once its evidence is generated | A solver without progress still certifies; hand evidence is evidence (L22) | **Revise:** two statements, registered apart; preferred from scratch |
| D41 references | Atoms refer to roots, as the lifter emits them (REPORT-S4 F1) | A generated query posts on a matched predecessor and is searched without refusal (run) | **Revise:** legality at the posting branch is the premise; roots are the first sufficient case |
| D41 key consistency | A property of the term | False per term for generated code; true per path | **Revise:** pathwise, generated at every fuel |
| D42 (was: D28) | A lift belongs to whichever module derives it | Two derivations clash at an import | **Revise:** one owner, refusal at the declaration |
| D40 closer | Close an empty interval in the solver (REPORT-S4 F7) | Crossed bounds occur with a model, from the radius's sentinels (run) | **Revise:** a proposer of two-atom combinations, decided by the checker |
| D34 `let` | One rule with a fixed target | A bound recursion over an unknown has no fixed fuel | **Revise:** two rules, nested (done in V3) |
| D28 scope rule | A field is in scope under a decision on its own parent | Enough for products; a sum needs the constructor too | **Retain** for existence of fields; carry constructor evidence apart |

## 57. Step S5 (TASK-S5.md): discovery evidence generated; Q26 for a recursive query

Complete (S5.0 to S5.5); `doc/reports/REPORT-S5.md`. The three discovery statements are generated at every fuel, beside goodness and typing, and Q26 holds for `call5`, whose fuel grows with the observation.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| S5.0: the field post of a generated query, pinned (V1); a generated term that fails `KeysOK` (C4's term) | D41, L24 | `predQ_run`, `c4_guards`, `c4_not_keysOK` (`Cleap/Tests/S5Evidence.lean`) |
| S5.0: generated declarations clear section variables; typing and the bound for plain definitions with parameters | L20, Q20 | `Types.atRoot`; `Cleap/Meta/ParamEvidence.lean` (`f.L.typed`, `f.L.aw`) |
| S5.1: no refusal and derivation from success with the reference premise at the posting branch (C1); `RootRefs` a sufficient lemma | D41, Q26, L19 | `RefsLegal`, `no_refusal_legal`, `derivation_of_semA_legal`, `RootRefs.legal` (`KicsLean/Derive.lean`) |
| S5.1: legality of references in scope, its bridge to the premise; the no-alias invariant | D41, L19, L24 | `KicsLean/Legal.lean` (`AtomRefs`, `N.L.Legal`, `Bool.L.Legal`, `LegalS`); `LegalS.refsLegal`, `NoAssume`, `DInv.noAlias` |
| S5.1: legality generated (C2); typing of a match site calling an atom helper; a wrong-type post and an undecided parent refused (V3, V4) | D41, D39, L20 | `Cleap/Meta/Legal.lean` (`q.legal`, `#logic_legal`), `connectLegal`, `cleap_legal`; `Typing.typedGroup`; `Cleap/Tests/S5Legal.lean` |
| S5.2: pathwise key consistency with a frame and regions; sequential composition, sharing, choice | D41, L19 | `KicsLean/KeyShape.lean` (`KeyS`, `Region`, `Disj`, `KeyS.seq`, `KeyS.bind`, `KeyS.choice`, `KeyS.keyCons`) |
| S5.2: key consistency generated at every fuel (C3, C4); the clash refused with its key and payloads (V2) | D41, L19, L20 | `Cleap/Meta/Keys.lean` (`f.L.keys`, `q.keyCons`, `#logic_keys`, `keycons`), `connectKeys`, `MonoTac` mode `keys`; `Cleap/Tests/S5Keys.lean`; `t6_q26`, `e12_constrained` |
| S5.3: the demand bound emitted per connection; a Boolean reference instance (C5) | D41, L19 | `T.L.instDemandBound` (`connectKeys`); `DemandBound KicsLean.Bool.L` (`Derive.lean`) |
| S5.4: Q26 for `call5` at every observation, rounds and stopping (C6); the fuel grows with the observation (V5); the mutant that allocates in the duplicated argument unpaired (V7) | Q26, L15, L19, L22 | `call5_derivation`, `call5_covered`, `call5_fuel_gt`, `call5_v5`, `call5M_unpaired` (`Cleap/Bridge/S5Call5.lean`) |
| S5.5: coverage from completeness and the generated evidence; completeness rules for a choice and an atom with fuel, and a let of a variable | Q26, L15 | `covered_of_cmpF`, `CmpF.choice`, `CmpF.atom`, `Cmp.letVar` (`Cleap/Bridge/S5Guard.lean`) |
| S5.5: a demanded guard beside a plain alternative (C7); the guard unsatisfiable (V6); Q26 for `predQ` with its field post (C8) | Q26, L17, L19 | `call6_covered`, `call6U_covered`, `call6U_only_zero`, `predQ_covered` |
| The new modules on the migration list | L13, A1 V6 | `scripts/check-classical.sh` |

## 58. Step B3 (TASK-B3.md): certification and coverage as registered statements

Complete; `doc/reports/REPORT-B3.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| B3.1: certification, a fixed statement at every schedule; its evidence, goodness and typing (N1) | D41, L19, L22 | `Certified`, `Certified.of_good_typed` (`Cleap/Bridge/Statement.lean`) |
| B3.1: coverage per observation, every late round and the stopping run under one valuation; for all observations or a named list; the scalar view; the default schedule; progress of a schedule (N2–N4) | D41, Q26, L19, L22 | `CandCovers`, `RoundsCover`, `StopCovers`, `CoversObs`, `Covered`, `CoveredOn`, `scalarView`, `defaultSchedule`, `SchedProgress` |
| B3.1: coverage of one observation from a derivation, the route S5 will generate | D41, Q26 | `coversObs_of_derivation` |
| B3.1: a finite table refused as coverage (W3); certification of an untyped query refused with the typing reason (W4) | N3, N7, D39 | `notCoverageMsg`, `requireTypedCtx` (`Cleap/Meta/Capability.lean`); `ClaimsTests.lean`, `ClaimsTypingTests.lean` |
| B3.2: registration of both claims; specification, scope and schedule read off the coverage theorem; a stated schedule per query; the evidence split by hand and generated and its kind (N5, N7) | D32, D41, L20, L22 | `Capability.certified`, `Capability.covered`, `registerCoverage`, `ClaimInfo`, `claimExt`, `claimEvidence`, `evidenceKind`, `scheduleExt`, `@[logic_schedule]` |
| B3.2: the record and the claims report; the combined claim derived (N6; W1, W2, W5, W6) | D41, L20 | `#logic_record`, `#logic_claims`, `certifiedOutcome`, `coveredOutcome`, `certified_covered` |
| B3.2: `t6` certified and covered (M1, M2); `e12` certified and its plain answer covered (M3) | D41, Q26 | `t6_certified`, `t6_covered`, `t6View`, `enc_ofVal` (`Cleap/Bridge/T6Run.lean`); `e12_cert`, `e12_plain_covered` (`Cleap/Bridge/ClaimsTests.lean`) |
| B3.3: no candidate of `t6` at `(2, 0)`, at any index of any schedule (M4) | Q26, L17 | `t6_not_covered_20` |
| B3.4: one constructor of the typing statement, the independent check against the program, the diagnostic and registration agreeing (M5, W7) | D39, L20 | `fixedTypedStmt`, `typingSource` (`Cleap/Meta/Typing.lean`), `typedStmtOfProgram`, `requireTypedCtx`; `Cleap/Bridge/ClaimsTypingTests.lean` |

## 59. Step P3 (TASK-P3.md): the product owner's order and bound; the observation of a pair result

Complete; `doc/reports/REPORT-P3.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| P3.1: the order on pairs in the owner, generic in the field orders; preorder, `cut` least, the constructor and narrowing monotone (I1) | F1, F2, D42, L16 | `Prod.L.Approx`, `Approx.refl`, `Approx.trans`, `cut_le`, `mk_le`, `le_refl`, `narrow_mono`, `instMonoTarget` (`Cleap/Std/Prod.lean`) |
| P3.1: the monotonicity walk accepts a pair of connected types as scrutinee, argument and continuation argument; groups of match sites on two scrutinee types proved in batches (REPORT-P3 F2) | F2, L16 | `isOrderedPair`, `withMonoArgs`, `evidenceGroup` (`Cleap/Meta/Evidence.lean`) |
| P3.2: the bound on pairs in the owner; narrowing has one alternative (I2) | F3, Q20 | `Prod.L.AW`, `AW.mono`, `instAltShape`, `mk_aw`, `hole_aw`, `narrow_aw_one`, `narrow_aw` (`Cleap/Std/Prod.lean`) |
| P3.2: the bound walk accepts pairs; a pair-valued result refused naming P3.4 (X1, X4) | F3, F4, Q24 | `isBoundedPair`, `hasAlts`, `altsGroup`, `emitAlts` (`Cleap/Meta/Alts.lean`) |
| P3.3: `=:=` on `Bool.L` monotone; the Boolean reference names it (REPORT-P3 F1, Fable's ruling) | L16 | `KicsLean.Bool.L.unify_mono` (`KicsLean/BoolUnifyMono.lean`); `refShapes` (`Cleap/Meta/Connect.lean`); `bitLinked` |
| P3.3: a free pair root iterates and runs: `q.R`, `q.alts`, exactness and instances, the run theorem with generated premises (I3, I4, X2) | Q24, L14, L19 | `Cleap/Bridge/PairIterates.lean` |
| P3.3: the diamond with the new tables (X3) | D42, O3 | `pairLe`, `pairAW` (`ProdLegA.lean`); `ProdDiamond.lean` |
| P3.4: the observation of a pair result at the source (I5) | F5, F6, D41, L17 | `Cleap/Source/PairObs.lean` |
| P3.4: the joint instance lemma, fields realisable apart, exposure order (I6, I7, X6) | F5, F7, F8, D41 | `Cleap/Std/ProdJoint.lean` |
| The new modules on the migration list | L13, A1 V6 | `scripts/check-classical.sh` |

## 60. Step K3 (TASK-K3.md): a checked interval closer for the reference solver

Complete (K3.1, K3.2); `doc/reports/REPORT-K3.md`. K7's two claims proved for every stage, not only tabled (G6).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| K3.1: unit bounds read from atoms, with their multipliers and meaning (G1, G4) | D40, L3 | `upperB`, `lowerB`, `upperB_spec`, `lowerB_spec`, `upperB_holds`, `lowerB_holds` (`KicsLean/IntervalCloser.lean`) |
| K3.1: the two-atom combination accepted by the checker; the closer as a proposer (G1, G2, G3) | D14, D40, L3 | `pair_checkClose`, `pairOf`, `pairOf_checkClose`, `intervalCands`, `intervalCloser`, `intervalCloser_checkClose` |
| K3.1: J1, closure at every radius | D40, L19 | `intervalCloser_closes`; D2, D3 (`d2_closed`, `d3_closed`, `Cleap/Tests/IntervalCloser.lean`) |
| K3.1: J2 for every closer; enumeration unchanged on stores with a model (G5) | D40, L3 | `refSolverC_ne_close`, `refSolverC_interval_ne_close`, `intervalCloser_none_of_models`, `refSolverC_interval_of_models`; D1 (`d1_*`) |
| K3.1: what two unit bounds cannot close (D4) | D40 | `d4_no_model_cert`, `d4_no_proposal`, `d4_split`, `d4_leaves`, `d4_pair_closes` |
| K3.2: J3, K7 exhaustive from stage 2 at every stage, the plain answer its one candidate, covered | D40, L19, Q26 | `k7_interval_exhaustive`, `k7_interval_covered`, `k7_stages_interval` (`Cleap/Tests/K7Rounds.lean`) |
| K3.2: J4, no round of K7 exhaustive with no closer, at any stage | D40, L19 | `k7_noCloser_never`, `k7_noCloser_not_exhaustive_ge2`, `refSolver_Γ7` |
| K3.2: the round evaluated symbolically in credit and budget | L19, L24 | `k7_L_succ`, `pbfs7`, `search7_closed`, `search7_unknown`, `round7` |
| K3.2: D5, the rows of C3b and Y2 with the interval closer | D40, L3 | `d5_same`, `d5_b1_closed`, `d5_open`, `d5_open_comb`, `d5_open_pair`, `d5_open_none` |
| REPORT-S4 F7 qualified: tables, then theorems | G6 | `doc/reports/REPORT-S4.md` F7 |
| The new module on the migration list | L13, A1 V6 | `scripts/check-classical.sh` |

## 61. Design round after steps S5, B3, P3 and K3 (`doc/REVIEW-B3-K3-P3-S5.md`) → planned verification

This round keeps the architecture. It records a third direction beside certification and coverage (source soundness, D41), the two laws a supplied view owes, what a named list and the combined corollaries do and don't promise, the plan for the interval closer as the default (D40), the changed plan for a pair result (Q24), the owner registry (D42), the scope of a record's claims (D32), the typed certification capability (D39), and a new question, Q27 (posting through an alias). L19 and Q26 gain the status of step S5. The evidence kinds stay apart: universal theorems, per-query theorems, finite tables, and runs made here.

Two claims of the review were run on Lean 4.25.0 at `0b0d0fe` before they entered the design.

- **The interval closer refines one solver invocation.** Over 1,885 stores of up to three atoms on two columns, radii 0 to 3, and depths and budgets from 0 to 6 taken independently (188,500 runs), `solveW` with `refSolverC intervalCloser r` and with no closer return equal credit and leaf lists equal position by position, except unresolved becoming closed. They differ in 37,760 runs; no exception. Evidence, not a proof (`doc/TASK-K4.md`).
- **A raw pair can lack a common model.** `Prod.L.mk (.hole i) (.hole i) : Prod.L N.L (Prod.L N.L N.L)` is returned by the probe as a value under the empty map, and no tree decodes as both a number and a pair (proved, axiom `propext`) (`doc/TASK-P4.md`).

Three were confirmed by reading `Cleap/Bridge/Statement.lean`: the combined corollaries return `RoundsCover` and drop the stopping form; `CoveredOn` promises nothing for an entry that isn't an observation; `SchedProgress` reads a stage's credit and solver and nothing else. A full build did not complete here for lack of memory, so the test tree was not run. Sections 62 to 66 are reserved for steps V4, B4, K4, P4 and S6.

| Decision or question | Requirements | Evidence today | Planned |
| --- | --- | --- | --- |
| Q26, D34 The correspondence generated | L15, L16, L19 | `CmpF` by hand for `call5`, `call6`, `predQ`; five discovery families generated (S5) | V4.1 to V4.3: completeness and soundness emitted by a walk; route theorems with no pairing rule named |
| D41 Source soundness | L15, L17 | The soundness half of `SourceLevelA` for `t6`; not a registered statement | B4.2: a third statement; V4 (G5): for `call5` from generated evidence; the sharing mutant refused |
| D41 Certification and coverage aren't correctness | L17, L22 | Argued from the definitions | B4.1 (T1): a query `one ? two` against the specification `one` |
| D41 A supplied view | L17, L20 | `t6View` accepted without laws | B4.4: projection and correspondence; a constant view and a spare-root view refused |
| D41 Named positives | L22 | `CoveredOn` holds for an impossible entry and the empty list (read) | B4.3: a form with a proof per entry; the empty list refused |
| D41 The full conjunction | L19 | Corollaries drop `StopCovers` (read) | B4.3 (T5) |
| D41 Progress for derived coverage | L19, L24 | `SchedProgress` ignores nodes and fuel (read) | B4.1 (T3, T4): two starved schedules; B4.6: `PathProgress`, defined and tested, not yet a route |
| D32 Scope of a claim | L20, L22 | Taken from the head of the proof | B4.5: from the checked type; a wrapper test |
| D39 Typed certification | L20 | `Certified` alone is registered | B4.5: typing and certification together as the public capability |
| D40 Local refinement of the closer | L3, L19 | 188,500 runs here | K4.1: the theorem |
| D40 Extremal closer | L24 | Pairwise, quadratic | K4.2: per-column extrema, equal existence of a checked closure |
| D40 Refutation progress | L19 | K7 as tables; D4 as the limit | K4.3: relative to a class, closed under adding atoms |
| D40 The default | L19, L22 | `defaultSchedule` has no closer | K4.4: migration with every registered statement rechecked; a named control |
| Q24 A pair result | L14, L17 | The joint relation specified (P3); the raw pair has no common model (run) | P4.1, P4.2: one step at the same map; a constructed common valuation; shaped defaults |
| Q27 Posting through an alias | L14, L17, L19 | Declined: alias-free maps only (S5); refused at run time (S4) | S6: representatives with three laws, admission, a stable store, seven cases |
| D42 The owner registry | L16 | Tables in the owner; no registry | Not planned yet: after P4, with `ApproxTrans` and an owner for `Bool` |
| Q25 Allocation in recursive steps | L8, L15 | Specified in Q25 | After V4 |
| D36 Projection for a capsule | L17, L18 | `searchIStages_cert` for log columns | After B4 |

### L23 applied to the decisions this round changes

| Decision | Original assumption | What is known now | Outcome |
| --- | --- | --- | --- |
| D41 directions | Two claims, and their conjunction is the strong one | A faithful target can certify and cover with a spurious answer | **Revise:** three independent directions; correctness is a fourth, derived name |
| D41 supplied view | A view is a way of reading a candidate | A degenerate view satisfies the statement with unrelated content | **Revise:** two laws, shown as evidence of the claim |
| D41 derived coverage | Progress of the solver per stage suffices | Unchanged when nodes are zero or fuel is frozen (read) | **Revise:** a condition per path at the allowance that reaches the leaf |
| D40 default | The closer needs monotonicity in the budget (REPORT-K3 F4) | A local refinement holds on every run tried, and is stronger | **Revise:** prove the local theorem; monotonicity is not a prerequisite |
| Q24 pair instances | Unite the maps of the two fields (REPORT-P3 F6) | `simulate` needs one step at one map; two existence proofs don't combine; the raw pair is a counterexample (run) | **Revise:** prototype first; typing enters `has_instance` |
| D42 owner | The owner holds the lift | Order and bound tables have one identity too | **Retain**, extended: tables with the owner, and one registry |
| D32 scope | The proof's head names what is claimed | An opaque wrapper proves the same statement | **Revise:** from the checked type |
| D41 alias-free derivation | Enough for the queries at hand | Every unifying query is declined | **Retain** as the special case; Q27 opened |

## 62. Step V4 (TASK-V4.md): the pairing generated, completeness and soundness

Complete (V4.0 to V4.4); `doc/reports/REPORT-V4.md`. `#logic_pairing q` emits `q.T`, `q.toRef_eq`, `q.cmpF`, `q.snd` and `q.natOnly`; the coverage of `call5`, `call6`, `call6U` and `predQ` is registered from generated arguments only. C6 met in substance (3 hand items, none query-specific), not in the letter.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| V4.0: the hand proofs' rule applications pinned; the dry run from generic lemmas | D34, Q26 | `Cleap/Bridge/PairGenPins.lean`, `PairGenDryRun.call5_cmpF'` |
| Generic rules: equalities, `toRef` of guards, monotonicity of a generated recursion, guard supports, `IsRecP` | D34, D41, H4 | `CmpF.of_eq`, `Snd.of_eq`, `toRef_ensureL`, `recL_mono_all`, `recG_mono_all`, `BSupp`, `OpsSupp`, `Supp.ensureL_linAtom`, `ensureL_linAtom_mono`, `Supp.choice2`, `CmpF.letC`, `IsRecP.toRef` (`Cleap/Bridge/PairGenRules.lean`) |
| The translation: one prediction with roots, one normal form, one unification; the differ | H1, H3, H5 | `tgt`, `emitTarget`, `#logic_target` (`Cleap/Meta/PairTarget.lean`); `f.toRef_rec`, `M.toRef_case` |
| The emitters: completeness and soundness, goal-directed rules, side goals by the table | H2, H3, H6 | `emitCmpF`, `emitCmp`, `emitSnd`, `emitPairing`, `emitNatOnly`, `#logic_pairing` (`Cleap/Meta/PairGen.lean`) |
| Failure: refusal by name, nothing emitted, `from` checks only (C2–C5, H5) | H5, H6, H7 | `PairGenTests.lean` C2–C5, G7 differ pins, census refusals, `C4H.T` absent |
| G1–G3, H8: the four pairings, each of its hand statement | Q26, H8 | `call5.cmpF`/`.snd`, `call6.*`, `call6U.*`, `predQ.*`; `type_of%` examples |
| G4, C6: coverage registered from generated arguments; the hand evidence guarded | Q26, D41, L22 | `call5_covered_gen`, `call6_covered_gen`, `call6U_covered_gen`, `predQ_covered_gen` (`Cleap/Bridge/PairGenReg.lean`); `#logic_record` pins; the C6 `run_meta` guard |
| G5, G6: soundness of a run from `q.snd` | D34, Q26 | `sound_of_snd` (`PairGenRules`); `call5_run_sound`, `call6U_only_zero_gen` |
| G7: mutants refused; the mutant's own pairing observes 2 | H7 | `call5M_obs_two` |
| C7: axioms | L13 | `#print axioms` pins in `PairGenTests.lean` |

## 63. Step B4 (TASK-B4.md): what the registered claims let a user infer

Complete; `doc/reports/REPORT-B4.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| B4.1: certification and coverage hold while the target adds an answer (T1) | D41, L17 | `oneTwo_certified`, `oneTwo_covers_one`, `oneTwo_not_sound` (`Cleap/Bridge/B4Tests.lean`) |
| B4.1: two starved schedules keep `SchedProgress`; without nodes no round has a candidate, with fuel frozen `call5`'s 4 is never covered (T3, T4) | D41, L19 | `ISchedule.noNodes`, `ISchedule.frozenFuel`, `SchedProgress.noNodes_iff`, `SchedProgress.frozenFuel_iff`, `roundI_noNodes`, `not_coversObs_noNodes` (`Cleap/Bridge/Statement.lean`); `call5_frozen_not_covered` |
| B4.1, B4.3: a named list with an impossible entry registers with its qualification; the empty list is refused (R1) | D41, L22 | `isEmptyList`, `registerSpecClaim` (`Cleap/Meta/Capability.lean`); `w5q_on5`, `w5q_onNil` |
| B4.2: source soundness, a third statement at every schedule; its evidence from the bridge's soundness direction and soundness of the search; registered as `sound` (T2) | D41, L15, L17, L22 | `SourceSound`, `SourceSound.of_semA`, `SourceSound.of_answersA`, `SourceSound.of_sourceLevelA`; `Capability.sound`; `t6_sound` (`Cleap/Bridge/T6Run.lean`), `e12_sound`, `oneTwo_sound`, `sound_of_snd` |
| B4.3: correctness, a fourth claim derived from the three for one specification and view, never the badge (Z3) | D41, L22 | `Correct`, `Correct.spec`; `sameSpec`, `derivedText` |
| B4.3: named positives, each entry shown to be an observation; the combined corollaries with coverage whole (R2, T5) | D41, L19 | `CoveredNamed`, `CoveredNamed.on`, `Covered.named`, `certified_covered`, `certified_coveredOn`, `certified_coveredNamed`; `oneTwo_named`, `oneTwo_named_three_false`, `call5_both` |
| B4.4: the laws of a supplied view, stated about the program (projection, anchoring, correspondence) and the optional converse; registered with `@[logic_view]`, required by a supplied specification, their evidence the claim's (T6, T7, R7) | D41, L17, L20 | `ViewLaws`, `Lossless`, `ViewLaws.sourceSound`; `registerView`, `viewKey`, `losslessKey`; `t6_viewLaws`, `t6_lossless`, `constView_not_projection`, `spareView_not_anchored`; `zq_viewLaws`, `zq_covered` |
| B4.5: the record and the summary: three directions apart, threshold per observation and fee slice, the kind of specification, Z4's qualification; scope from the checked type, a recognised specialisation named with its arguments; typed certification as the conjunction, bare `Certified` registered without typing (R3–R6) | D32, D39, D41, L20, L22 | `#logic_record`, `#logic_claims`, `typedCertText`, `claimSummary`, `evidenceKind`, `requireCtx`; `w5q_cert`, `oneTwo_cert_direct`, `hOff_cert` (`Cleap/Bridge/ClaimsTypingTests.lean`); records of `t6`, `e12`, `call5`, `call6`, `predQ` |
| B4.6: progress along a path, the sufficient condition for derived coverage; the reference schedule has it, the two starved ones don't (T8) | D41, L19, L24 | `leafAllowance`, `PathProgress`, `PathProgress.ref`, `PathProgress.not_noNodes`, `PathProgress.not_frozenFuel` |

## 64. Step K4 (TASK-K4.md): the interval closer refines the box step; extrema; the default

Complete (K4.1 to K4.4; optional K4.5 not done); `doc/reports/REPORT-K4.md`. The default schedule is `refSchedule intervalCloser`; the schedule with no closer is the named control.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| K4.1: A1, crossing unit bounds make the box step answer unknown at every radius | D40, L3 | `Crossing`, `boxStep_unknown_of_crossing`, `boxStep_unknown_of_intervalCloser`, `upperOf_of_upperB`, `lowerOf_of_lowerB` (`KicsLean/IntervalRefine.lean`) |
| K4.1: A2, the local refinement (equal credit, leaves related position by position) | D40, L3, L19 | `solveW_interval_refines`; generic `solveW_refines` over `StepRef`; `stepRef_of_crossing` |
| K4.1: A3, the first model and its position kept | D40, L19 | `interval_first_model`, `interval_first_model_index`, `interval_solve_first_model` |
| K4.1: S1, the brute-force comparison as a regression | L3, L24 | `s1Summary` (34,725 runs), `refinesB_sound` (`Cleap/Tests/IntervalRefine.lean`) |
| K4.2: the extremal closer, one pass with a per-column table | D40, L24 | `extremalCloser`, `xGo`, `XTable`, `xVisits`, `xVisits_le` (`KicsLean/ExtremalCloser.lean`) |
| K4.2: A4, equal existence of an accepted closure; equal runs | D40 | `extremal_iff_interval`, `extremalCloser_eq_none_iff`, `intervalCloser_eq_none_iff`, `solveW_extremal_eq_interval`, `solveW_closer_eq` |
| K4.2: S2, K3's controls with the extremal closer; S3, the cost counted | D40, L24 | `s2_*`, S3 `#guard`s (`Cleap/Tests/IntervalRefine.lean`) |
| K4.3: A5, refutation progress relative to a class closed under adding atoms | D40, L19 | `RefProgress`, `refProgress_crossing_extremal`, `refProgress_crossing_interval`, `Crossing.mono`, `crossing_cons` |
| K4.4: A6, the route over any closer; the default moved; the named control | D40, L8, L19, L22 | `covered_of_cmpF` (`Cleap/Bridge/S5Guard.lean`), `defaultSchedule`, `noCloserSchedule`, `defaultSchedule_eq` (`Cleap/Bridge/Statement.lean`); the registered statements `t6_covered`, `e12_plain_covered`, `gq_covered`, `call5_covered`, `call6_covered`, `call6U_covered`, `predQ_covered` |
| K4.4: S4, records name their schedule; the default pinned | L22 | unchanged record pins; `default_is_interval`, `#print` pins (`Cleap/Tests/K7Rounds.lean`) |
| K4.4: S5, K7 at the default and the control | D40, L19 | `k7_default_covered`, `k7_control_never`, `k7_extremal_exhaustive` |
| K4.4: S6, no witnessed label lost on the rows of C3b | D40, L3 | `s6_radius4`, `s6_radius2` |

## 65. Step P4 (TASK-P4.md): a pair result, one step of simulation and a common model

Complete (P4.0 to P4.3); `doc/reports/REPORT-P4.md`. The pair's obligations of `Completes` as theorems beside the class; no instance for `Prod.L`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| P4.0: the hazard, a number hole and a pair hole at one root, a value of the probe with no joint instance (B1) | Q24, D28, L14 | `no_common`, `raw_probe`, `raw_fields`, `raw_no_joint` (`Cleap/Tests/ProdP4.lean`) |
| P4.0: fields guarded by `x = 0` and `x = 1`: no probe value under any well-scoped map, no step to a value (B6) | Q24, D41 | `apart_never_value`, `apart_no_step` |
| P4.1: the probe and children equations of a pair, five outcomes of the left field (B2) | Q24, L24 | `probe_mk`, `probe_mk_value`, `probe_mk_fail`, `probe_mk_cut`, `probe_mk_need`, `probe_mk_assume`, `children_mk`, `children_mk_value`, `children_mk_left` (`Cleap/Std/ProdStep.lean`); `b2_*` |
| P4.1: one step of simulation at one map, the meaning unchanged (B3); W2 at an argument hole | Q24, L17, L24 | `Good`, `HoleComplete`, `holeComplete_N`, `holeComplete_Bool`, `hole_value`, `simulate`, `one_step`; `b3_N`, `twoCoins_step`, `twoCoins_second` |
| P4.1: `(zero, failed)`: no total instance; the selected left field gives `zero` (E3) | D41, D20, Q24 | `e3_no_instance`, `e3_probe`, `e3_first` |
| P4.2: the common model `smodel Γ D` for a typed pair under a compatible map (B4) | Q24, D28, L14, L17 | `ValTY`, `probe_ok`, `probe_value`, `decodePair_wellTyped`, `sem_value`, `common_model`, `common_model_mk` (`Cleap/Std/ProdModel.lean`); `b4_xy`, `b4_Dx` |
| P4.2: a shaped default for a fresh pair hole, and sharing on the diagonal (B5) | Q24, D28 | `b5_shaped`, `b5_untyped_fails`, `b5_diagonal`, `b5_shared` |
| P4.2: the hazard rejected by typing in both contexts, and through an alias by compatibility (E1) | Q24, D28, D39 | `e1_untyped`, `e1_num`, `e1_pair`, `e1_alias_ws`, `e1_alias_probe`, `e1_alias_typed`, `e1_alias_incompatible`, `e1_alias_no_joint` |
| P4.2: a binary constructor for a number hole fails compatibility (E2) | D28, Q24 | `e2` |
| P3's I6, I7 unchanged (E4) | D41 | `ProdP4.lean` §E4 |
| P4.3: the recommendation, a typed variant of `has_instance`, untyped `simulate` at a scope | Q24, D41, D42 | `doc/reports/REPORT-P4.md` F2, F3, §3 |
| The diamond's count leaves out equation lemmas Lean realizes downstream | D42, O3 | `realizedEqn` (`Cleap/Bridge/ProdDiamond.lean`) |

## 66. Step S6 (TASK-S6.md): posting through an alias, the prototype

Complete (S6.0–S6.4); `doc/reports/REPORT-S6.md`. Nothing of the search, the store or the legality walk changed in place; the alias-aware forms are beside them (X7).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| S6.0: the seven cases as the present search behaves | Q27, L19 | `today_M1`, `today_M2`, `today_M3`, `today_M5`, `today_M6`, `today_M7`, `today_store_M1` (`KicsLean/AliasMatrix.lean`) |
| S6.1 (X1, R1): the representative is `canon`; it ends, keeps the type code, and keeps the value of a reachable ID | Q27, L14 | `canon_ends`, `canon_typeCode`, `canon_value`; `canon_value_dead` (the premise is needed) (`KicsLean/AliasBranch.lean`) |
| S6.2 (X2, R2): admission is G9's reachability, read through the parent's representative | Q27, D37, L17 | `LinAtom.refsOKA`, `refsOKA_spec`, `refsOKA_reads`, `Branch.ValidA.reads` |
| S6.2 (R3): alias-aware validity and its preservation by the children | D37, L19 | `Branch.ValidA`, `ValidA.post`, `ValidA.extend`, `bchildrenA`, `bchildrenA_valid` |
| X7: agreement with the present forms on alias-free maps | D37, D36 | `refsOKA_eq_refsOK`, `validA_iff_valid`, `bchildrenA_eq`, `refusedPA_eq`, `refusalOfA_eq`, `brecordA_eq`, `exactStoreA_noAlias`; `Valid.toA`, `refusedPA_le` |
| S6.3 (X3, X4, R4): raw log, canonized at store construction; the store exists, is sound and complete | D36, L14 | `AtomLog.canonize`, `exactStoreA`, `Branch.ValidA.canonize`, `exactStoreA_of_validA`, `exactStoreA_sound`, `exactStoreA_complete`, `exactStoreA_law` |
| S6.3 (R5): stability under later aliases; certificate replay | D36, L19 | `AtomLog.canonize_extends`, `allTrue_canonize_stable`, `Branch.ValidA.stable`, `leafLabelA`, `leafLabelA_none` |
| S6.4 (X6, R6): the matrix as represented assignments or refusals, whole rounds of the present and the prototype search | Q27, L19 | `Represented`, `M1`, `M1_valid`, `M1_store`, `M2_admitted`, `M2_holds_iff`, `M2`, `M3`, `M4`, `M5`, `M6`, `M7`; `bbfsA` |
| The new modules on the migration list | L13, A1 V6 | `scripts/check-classical.sh` |

## 67. Design round after steps V4, B4, K4, P4 and S6 (`doc/REVIEW-B4-V4.md`) → planned verification

This round keeps the architecture and sets the next milestone: from one declaration, a Lean proof of exactly the correctness claim its record shows. It records what correctness means when a view can return nothing (D41), the status of generation and the three questions it leaves apart (Q26, D34), the admission rule for a closer (D40), the split interface for a pair result (Q24), the answer to Q27 with the public model kept over raw columns (D36), and four counts in a record (D32). L19, D42 gain status lines.

Two claims of the review were run on Lean 4.25.0 at `f5a2459` before they entered the design.

- **A partial view hides a spurious answer.** For any program, the laws of a view that shows one tuple on chosen instances and nothing elsewhere hold with no premise about what the program computes outside them (`filt_laws`, no axioms); supplied source soundness follows for every good, typed program. The concrete instance on `oneTwo` was not run (`doc/TASK-B5.md`, H1).
- **Two raw columns collapse into one canonical column.** Under the map of case M1, a log with posts on `x.0` and `y.0` has two raw columns and one after canonizing, and both posts are admitted through representatives (`doc/TASK-S7.md`, Z1).

Three points were confirmed by reading: the four records of `Cleap/Bridge/PairGenReg.lean` say `sound: not registered`, and three have no certification; `Certified` names the raw log's columns where `exactStoreA_complete` reads canonical ones; correctness in a record rests on a comparison by position at display (`sameSpec`). Astra's argument about a recursive scrutinee was not run; step V6 tests it first (L5). The library builds here; the test tree does not (memory, at `Cleap.Tests.ExactStore`), so no module under `Cleap/Bridge/` that depends on it was rebuilt.

A correction to `doc/reports/REPORT-V4.md` (G4): `predQ`'s coverage was first registered by step B4 (`predQ_covered`, `Cleap/Bridge/S5Guard.lean`); step V4 replaced its evidence. Sections 68 to 72 are reserved for steps V5, B5, V6, S7 and P5.

| Decision or question | Requirements | Evidence today | Planned |
| --- | --- | --- | --- |
| Q26 A proof of the shown claim from one declaration | L15, L20, L22 | Both halves generated for four queries; soundness and three certifications unregistered; route theorems by hand (read) | V5.3, V5.4: three independent bridges, generated registration, `q.correct`; V5.5: a fresh client module |
| D34 Independent emission | L16, L22 | Both halves or neither; `natOnly` with completeness | V5.2: three requests and a diagnostic; `caseRec` sound alone |
| D32 Four counts | L22 | An allowlist that exempts the route | V5 (I4, I6): zero query lemmas and zero wiring by hand; B5.6: the record's display |
| D41 Correct for a view | L17, L20 | `filt_laws` (run here); T1 of step B4 | B5.0: the countermodel on `oneTwo`; B5.1: definedness and two transfers; `t6` at the reader's term |
| D41 Three facts of a supplied specification | L20, L22 | A label, "restricting" | B5.2: inhabited or empty; converse or strict loss; total or partial |
| D41 One assembled claim | L20, L22 | Comparison by position at display (read) | B5.3: an elaborator that returns `Correct`; slots; conflicts at import |
| D41 Lists | L22 | `e12` on a bare list | B5.4: `CoveredNamed` for `e12`; `CoveredOn` conditional |
| L19 The run theorem from path progress | L19, L24 | `PathProgress` with one positive and two negatives | B5.5: both uses; resource facts apart from the solver clause |
| D32, D40 The closer in a record | L22 | A record names a schedule | B5.6 |
| Q26 A case whose branches recur | L15, L16 | Refused (`caseRec`) | V6.1, V6.2: the rule; V6.4: the dispatch, after V5 |
| Q26 A recursive scrutinee | L15, L16 | An argument, not run | V6.3: the hazard as a theorem, then a rule or the blocking obligation |
| Q27, D36 The switch to representatives | L14, L17, L19 | A prototype beside the search (S6); the column mismatch (run here) | S7.1: the column map and expansion; S7.2: one change; S7.4: the witness stream |
| Q27 A bind guard in legality | L19 | `t6` checked at fuel 0 | S7.3 |
| Q24 The split interface | L14, L17 | Two theorems beside the classes (P4) | P5.0 to P5.2: the typed obligation, scalars, the owner's instances |
| Q24 The search on a pair program | L14, L17 | `searchAt_compatible` needs an instance the pair lacks | P5.3, P5.4: answers compatible and sound; nested pairs; one query to its joint relation |
| D40 Extremal table, a statement about rounds | L24 | Equal runs; about 1.5 times faster | Not planned: waits for a client |
| Q25 Allocation in recursive steps | L8, L15 | Specified in Q25 | After V5 and V6 |
| Q26 A theorem about a fragment | L15 | A partial metaprogram, checked per query | After V5: the translation as a Lean function |

### L23 applied to the decisions this round changes

| Decision | Original assumption | What is known now | Outcome |
| --- | --- | --- | --- |
| D41 `Correct` | Three directions for one specification and view are correctness | A view may return nothing, and its laws hold for every program on what it declines (run) | **Revise:** correct for the view; two transfers reach the reader's relation |
| D41 restricting | A label for a specification that owes no converse | An empty specification passes; no converse proof isn't a loss | **Revise:** three facts, each proved or unknown |
| D41 the correctness line | Decided when the record is shown | It rests on positions of arguments, not on a term | **Revise:** one elaborator builds the term; record and client share it |
| D34 emission | Both halves together (atomicity) | Soundness covers a wider fragment and needs no number-only premise | **Revise:** independent requests, each atomic |
| D32 by hand | One count | A route with no mathematics is still wiring; a library theorem isn't generated | **Revise:** four counts |
| D40 default form | Move to extrema (step K4's brief) | Equal runs; the table is a stack of closures | **Retain** pairwise until the table is indexed and a gain is measured |
| Q24 interface | One class with two untyped obligations | The untyped existence is false for a good, typed pair (step P4) | **Revise:** split; typed existence under a compatible map |
| D36 public model | Columns of the log | Canonical columns can be fewer than raw ones (run) | **Retain** the raw statement; expand the model through a checked map |
| Q27 | Open | Representatives and reachability exist already; the log stays raw | **Answer** recorded; the switch planned as one change |

## 68. Step V5 (TASK-V5.md): from one declaration to a proof of its correctness claim

Complete (V5.0–V5.5); `doc/reports/REPORT-V5.md`. A fresh client module gets `q.correct` with no query lemma and no registration by hand.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| V5.0: the records before the step | D41 | I1 (`/mnt/project-files/v5/i1-records.txt`; pins at PR 150's parent) |
| V5.1: the route below the examples, with no aliases | D32, L22 | `Cleap/Bridge/PairRoute.lean` (`covered_of_cmpF`, `CmpF.choice`, `CmpF.atom`, `Cmp.letVar`, `suppEnv_get`, `enc_ofVal`, `value_toRef`); I2 and the debt ratchet in `PairRouteClient.lean` |
| G1: source soundness from the soundness half | D41, L15 | `PairRoute.sourceSound_of_snd` |
| V5.2: three requests and a diagnostic, each atomic; the shared target rechecked; `natOnly` only with coverage | D34 (J1, J2, J3, J8) | `#logic_pairing`, `#logic_pairing_snd`, `#logic_pairing_cmpF`, `#logic_pairing?` (`Cleap/Meta/PairGen.lean`); `PairTarget.emitTarget`; G4, G5, I3 (`V5Emission.lean`) |
| V5.3: the three bridges and the joint pairing | D41, Q26 (J4, J5) | `covered_of_pairing`, `correct_of_claims`, `sourceLevelA_of_halves`; G3 `PairGenReg.call5_joint` |
| V5.4: claims generated and registered; hand registrations removed | D41, L20 (J6, J7) | `#logic_claims`; G2 for `call5`, `call6`, `call6U`, `predQ`; I6 counts (`PairGenReg.counts`); I7 axiom pins (`PairGenTests.lean`) |
| V5.5: the acceptance test in a fresh client | D41, D32 | G6, I4, I5 (`V5Client.lean`: `sixFree.correct`; counts (n, 1, 0, 0); soundness alone for `sixFreeS`) |
| Axioms | L13 | `#print axioms` pins in `PairRoute.lean`, `PairGenTests.lean`, `V5Emission.lean`, `V5Client.lean` |

## 69. Step B5 (TASK-B5.md): correctness when a view can return nothing; one assembled claim; the run theorem

Complete (B5.0–B5.6); `doc/reports/REPORT-B5.md`. A record says which relation is correct (the view's, or the reader's with the converse and definedness), from one proof term that `logic_correct%` returns.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| B5.0: Astra's countermodel, in general form | D41 (H1) | `B5Tests.filtView_laws` (no axioms), `h1_laws`, `h1_lossless`, `h1_sound`, `h1_covered`, `h1_correct_view`, `h1_not_reader_sound` |
| B5.1: definedness of a view, or an example where it is undefined | D41 (Y2, H4) | `ViewDefined`, `ViewPartialAt`, `ViewDefined.scalar`, `ViewDefined.candidate` (`Statement.lean`); `T6Run.t6_defined`; `B5Tests.h1_partial`, `h1_not_defined` |
| B5.1: the two transfers to the reader's relation | D41 (Y3, H2, H3, H5) | `Covered.toReader`, `SourceSound.toReader`, `Correct.toReader`, `Correct.of_claims`; `T6Run.t6_correct_reader` |
| B5.2: three facts of a supplied view | D41, L22 (Y4, H6) | `SpecInhabited`, `SpecPositives`, `SpecEmpty`, `LossAt`; `@[logic_view q]` registration (`viewFactStatement?`); `zq_loss`, `zq_empty`, `t6_spec_positives`; `factsText` |
| B5.3: one slot per claim; `replaces`; conflicts between imports diagnosed, order-independent | D32 (Y6, O4, O5) | `claimSlot`, `checkSlots`, `slotConflict?`, `checkLawsReplacement`, `checkViewDeps`, `slotFind` (`Capability.lean`); `SlotA`, `SlotB`, `SlotAB`, `SlotBA`, `LawsDiamond`, `SlotSurvivor`; `B5Tests` §O5 and §Replacements |
| B5.3: correctness assembled once, by the record and by the client | D41, L20 (Y5, O3, O6) | `assembleCorrect`, `logic_correct%`, `correctText`; `B5Tests` §O3, `t6_correct_client`, `oneTwoB_correct_view` |
| B5.4: coverage of a list is named positives or conditional | D32 (Y8) | `ClaimsTests.e12_named_covered`, `e12_obs1`; the `CoveredOn` badge |
| B5.5: the run theorem from path progress | L17, L19 (Y9, H7) | `PathRun.lean`: `PathProgress.iff`, `witnessed_of_derivation_solver`, `run_witnessed_path`, `run_stream_stop_path`, `coversObs_of_run`, `coversObs_of_empty_log`, `coversObs_of_path`, `coversObs_of_derivation'`, `ResourceProgress.ref`, `LeafProgress.ref`, `ResourceProgress.not_noNodes`, `ResourceProgress.not_frozenFuel` |
| B5.6: the record's closer and counts | D32 (O7, O8) | `closerText`, `countsText`; `#logic_record oneQ`, `#logic_record t6`, `PairGenReg` records |
| Axioms | L13 | `#print axioms` pins in `B5Tests.lean`, `T6Run.lean`, `PathRun.lean` |

## 70. Step V6 (TASK-V6.md): a case whose branches recur; a recursive scrutinee

Complete (V6.1 to V6.4); `doc/reports/REPORT-V6.md`. Both stages of a case whose branches recur are proved as rules at the generator's one-fuel prediction; the hazard of a recursive scrutinee is a theorem, and it is a hazard for the proof, not the prediction.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| L2: the reference case is jointly monotone in fuel, branches and scrutinee | D38, Q26 (W3) | `caseG_mono_all`, `caseL_mono_all`, `caseL_refines` (`Cleap/Bridge/CaseRec.lean`) |
| L1: stage one, scrutinee at one target, branches over refining families | Q26, D38 (W1, W2) | `CmpF.caseF`; soundness by `Snd.case` per fuel (`Snd.caseF`) |
| Selection is stable along the term order | D38, Q26 (W5) | `csel_approx`, `csel_approx_zero`, `csel_approx_succ` |
| L6: stage two, a refining scrutinee family and a branch monotone in fuel and predecessor | Q26 (W5, first route) | `CmpF.caseRec`; stage one as its instance, `CmpF.caseF_of_caseRec` |
| L3: `caseRec` paired and covered by hand application of L1 | Q26, D41 | `caseRec_cmpF`, `caseRec_snd`, `caseRec_paired`, `caseRec_covered` (`Cleap/Bridge/CaseRecTests.lean`) |
| L4: a failing zero branch; every observation from the successor branch | Q26 (W2) | `caseFail_paired`, `caseFail_obs_succ`, `caseFail_answers_zero` |
| M1: `caseRec` refused before V6.4; generated after it | D34 | `PairGenTests.lean` (pinned) |
| V6.4, L7: the emitter's dispatch, stage one; `caseRec`, `caseFail`, `caseNestRec` generated; `caseRec` correct | Q26, D34 (W6) | `emitCmpF` (`Cleap/Meta/PairGen.lean`), `caseL_mono_all` in the monotonicity solver; `CaseRecGen.lean`; `#logic_claims caseRec` |
| M3: a recursive scrutinee refused, naming it | D34 (W6) | `#logic_pairing caseHaz` (`CaseRecGen.lean`); `V5Emission.caseScrut` |
| M4: no hand lemma in the generated proofs; axioms | D32, L13 | `PairGenPins.report` pins and the `run_meta` check (`CaseRecGen.lean`) |
| M2: a case on the predecessor nested in a recursive branch | Q26 | `caseNestRec_cmpF` (`CmpF.letF` over `Cmp.caseC`), `caseNestRec_paired` |
| L5: the hazard of W4 at two fuels | D38 (W4) | `caseHaz_hazard` (by the kernel) |
| L6's example: a recursive scrutinee paired | Q26 | `caseHaz_cmpF` (by `CmpF.caseRec`), `caseHaz_paired` |
| Axioms | L13 | `#print axioms` pins in `CaseRec.lean` and `CaseRecTests.lean` |

## 71. Step S7 (TASK-S7.md): the switch; the search reads references through representatives

Complete (S7.0 to S7.4); `doc/reports/REPORT-S7.md`. Admission, refusal, validity, labels and certification switched together (X2). No statement of `Cleap/Bridge/Statement.lean` changed: the public model stays over the raw columns, by expansion (X1).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| S7.0 (Z1, I1): the column mismatch; the matrix through the witness stream before the switch | Q27, D36 | `S7.z1`, `S7.z1_admitted`, `S7.runv`, `S7.beforeSwitch` (`KicsLean/S7Matrix.lean`) |
| S7.1 (Z2): canonized log, column map, expansion; `ModelCert` at the raw columns | D36, X1 | `AtomLog.canonize`, `AtomLog.colMap`, `AtomLog.expand`, `colMap_lt`, `expand_cert` (`KicsLean/Canonize.lean`); `exactStoreA_expand` (`KicsLean/AliasBranch.lean`) |
| S7.2 (X2): admission by reachability; validity through `Reach`; labels on the canonized store | D37, L17, Q27 | `LinAtom.refsOK` (`reachB`), `Branch.Valid`, `Branch.clog`, `leafLabel`, `refusalOf_deadField_iff` |
| Z3: soundness; fewer refusals | D37, L19 | `branch_sound`, `LinAtom.refsOK_of_scoped`, `LinAtom.refsOK_extends` |
| Z4, Z5: witnessed labels; certification with unchanged statements | D36, L14 | `branch_witnessed`, `leafLabel_some_of`, `exactStore_of_valid`, `searchIStages_cert`, `Certified.of_good_typed` |
| Z6: run theorems and derivation without alias-freedom | D37, Q26 | `run_witnessed_any`, `run_stream_stop_any`, `derivation_of_semA`, `derivation_of_semA_legal` (`NoAssume`, `DInv.noAlias` deleted) |
| X5: the alias-free special case | D37 | `refsOK_eq_scoped`, `reachB_eq_scopedInB`, `Branch.valid_iff_scoped`, `Branch.Valid.canonize`, `canonize_noAlias`, `expand_noAlias` |
| I2: the matrix after the switch | Q27, L19 | `#guard`s and table in `KicsLean/S7Matrix.lean` |
| S7.3 (Z7, X6): the bind-guard legality rule, sound and generated; `t6` without its fuel-0 check | L19, Q26 | `LegalS.bind`, `bind_rule_sound`, `N.L.unify_lg`, `Bool.L.unify_lg` (`KicsLean/Legal.lean`); generated `T.L.unify_lg` (`Cleap/Meta/Connect.lean`); walker (`Cleap/Meta/Legal.lean`); `t6.legal`, `t6_derivation` (`Cleap/Bridge/T6Run.lean`) |
| S7.4 (I3, I4): raw order; a repeated column | D36, X1 | `AtomLog.expand_getElem`, `AtomLog.expand_repeat`; `S7.tI3`, `S7.i3_colMap`, `S7.tI4` |
| I5, I6: records and benchmarks | L19 | `t6` record pin (`T6Run.lean`); `d5_open` row B5 (`Cleap/Tests/IntervalCloser.lean`) |
| The new modules on the migration list | L13, A1 V6 | `scripts/check-classical.sh` |

## 72. Step P5 (TASK-P5.md): a pair result, the owner's instances on a split interface

Complete for P5.0 to P5.4 (P5.5 not attempted); `doc/reports/REPORT-P5.md`. The interface is split (Q24): `Simulates`, untyped and at a scope, and `TermTyping`, typed. The product owner has instances of both, written by hand, generic in the field types.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| P5.0: the theorems that use `has_instance`, and whether each survives typed (G1) | Q24, D28 | `REPORT-P5.md` §2, W4 table |
| P5.1: the untyped half, `Simulates`, with three hole facts; instances for `N.L`, `Bool.L` (G2, W1) | Q24, L17 | `Simulates`, `N.L.hole_complete`, `Bool.L.hole_complete` (`KicsLean/SplitComplete.lean`) |
| P5.1: the typed half, `TypedInstance` from `TermTyping`; agreement with the untyped form (G2, W2, W3) | Q24, D28, D39 | `TypedInstance`, `TypedInstance.ofTermTyping`, `TypedInstance.untyped`, `N.L.both_forms`, `Bool.L.both_forms` |
| P5.1: the search over the split interface: well-scoped maps, agreement, typed soundness, completeness | L4, L17, D39 | `searchAt_wellScoped_sim`, `searchAt_probe`, `searchAt_agree`, `searchAt_typed_sound`, `searchAt_typed_answers`, `searchAt_complete_sim` |
| P5.2: the owner's `Semantics`, `TermTyping`, `Simulates`, `Agrees` for `Prod.L α β` (G3, W5) | Q24, D41, D42 | `instSemantics`, `instTermTyping`, `instSimulates`, `instAgrees`, `hole_agree`, `agree`, `children_ws`, `simulate`, `typed_has_instance` (`Cleap/Std/ProdInst.lean`) |
| P5.2: the counterexample kept: the untyped obligation fails, the typed one holds (G4) | Q24, D28 | `g4_untyped_fails`, `g4_typed_holds` (`Cleap/Tests/ProdP5.lean`) |
| P5.2: the raw pair untyped under every context; a shaped default; the diagonal (I1 to I3) | Q24, D28 | `i1_raw`, `i2_shaped`, `i3_diagonal`, `i3_search` |
| P5.2: the owner check with the new instances (I6) | D42, O3 | `ProdDiamond`, `ProdNoOwner` unchanged |
| P5.3: soundness of the search on a typed pair program (G5); nested pairs (G6); guarded fields give no answer (I4) | Q24, D39, D41 | `pair_search_sound`, `g5_xySucc`, `g6_xp`, `i4_none`, `i4_no_joint` |
| P5.4: from run to joint relation, against the source's observations (G7) | D41, L15 | `twoFree_run`, `twoFree_complete`, `twoFree_sound`, `twoFree_matches`, `shared_run`, `shared_matches`, `choiceTwice_run` (`Cleap/Bridge/PairResultRun.lean`) |
| Not imported at the `Cleap` root: a generator attempt that escapes asynchronously (F5) | D42 | `Cleap.lean` note; `REPORT-P5.md` F5 |

## 73. Design round after steps V5, B5, V6, S7 and P5 (`doc/REVIEW-V5-V6-B5-P5-S7.md`) → planned verification

The acceptance test of the previous round passed: a fresh client gets a theorem of reader correctness with no proof about its query. This round keeps the architecture and sets the next priority as an interface that is stable under imports and incremental development (D41). It records the split interface as the target for every result type (Q24), the open question of products in atoms (Q27), two measurements of evidence and the library boundary (D32), both rules for a case (D34, D38), the raw-column prefix as the public guarantee (D36), the owner module (D42), and the retirement of the old schedule law as a condition (L19).

Three claims of the review were run on Lean 4.25.0 at `e3636c4` before they entered the design.

- **Two commands with one spelling.** With an inspecting command declared first and a generating one of the same spelling declared later, Lean runs only the second; a second use is an error, with no fallback to inspection (a scratch file of the same shape as `Capability.lean` and `PairGen.lean`; `doc/TASK-B6.md`).
- **The old schedule law isn't necessary.** For any schedule, the same schedule with a solver that answers unknown on the empty store keeps `PathProgress` and fails `SchedProgress` (`path_wrap`, `not_sched_wrap`; `doc/TASK-B6.md`, H1).
- **Completing the decisions alone violates a posted atom.** `smodel` gives an undecided number root zero, so `x ≥ 1` is false under it (`completion_misses`, no axioms). And a number field of an opened pair root is admitted today, of an unopened one refused, and a pair root itself refused (`doc/TASK-S8.md`).

Confirmed by reading: the name check that stops a second claim request; the error flag used to detect a failed registration; `PairRoute.correct_of_claims` and `Correct.of_claims` as the same term; `defaultSchedule` literal in the generator; `BranchTerm` and `LawfulAlts` taking `Completes`; the emitter's refusal of a recursive scrutinee and of unary recursion. The library builds here; the generator's module does not (its closure holds `Cleap.Tests.ExactStore`, which runs out of memory), so nothing that imports `Cleap.Meta.PairGen` was run. Step E3 removes that dependency. Sections 74 to 79 are reserved for steps B6, V7, P6, P7, S8 and E3.

| Decision or question | Requirements | Evidence today | Planned |
| --- | --- | --- | --- |
| D41 One assembling theorem | L22 | Two, the same term (read) | B6.1 |
| D41 Inspection apart from generation | L20, L22 | One spelling; the later command wins (run here) | B6.1 (O1): two names; inspection changes nothing |
| D41 Claims that grow | L20, L22 | A second request refused (read) | B6.2 (O2 to O4): reuse after checking origin, statement, registration; rollback of own additions |
| D41 A theorem of a named type | L20 | The assembler returns the strongest available | B6.3 (O5, O6): explicit reader and supplied requests; a named theorem fixed under replacement |
| D32 Origins | L22 | Two counts that disagree on registration | B6.4 (O7): origin of declaration and of registration recorded apart; two labelled measurements |
| L19, D41 Coverage at a schedule | L19, L24 | `SchedProgress` as the gate; `defaultSchedule` literal (read); `path_wrap`, `not_sched_wrap` (run here) | B6.5 (H1, H3, H4): the schedule's own `ResourceProgress` and `LeafProgress`; the old law retired |
| D34 The relation proved | L15, L20 | A record's header gives the reader's classification | B6.6 (O9): the proved relation on its own line |
| Q26, D34 A recursive scrutinee | L15, L16 | The rule proved; the emitter refuses (read) | V7.1, V7.2: dispatch with generated premises; `caseHaz` and three shapes |
| D34 Plain unary recursion | L16 | Refused; the client adds a parameter (read) | V7.3, V7.4: a fixed environment of zero or one parameters; a second client |
| Q24 The search off unconditional instantiation | L14, L17 | `BranchTerm`, `LawfulAlts` and the statements take `Completes` (read) | P6.0 to P6.4: census, bound law, branch interface, statements and generator together, a generic client |
| D42 One owner module | L16 | Instances in a second module, imported at the root | P6.5 |
| Q24 A source theorem for a pair result | L14, L15, L17 | Three programs at one round (P5); `Ctors` has no pair case, so no encoding instance for a pair can exist (read, after Codex's review of this round) | P7.1 to P7.4: `Ctors` and `Preserves` extended; a compositional encoding; `SourceLevel` against typed answers; a generated query |
| Q27 A number field of a pair under a constraint | L14, L17 | `completion_misses` and the admission table (run here) | S8.1 to S8.3: one valuation from the checked model; alias; contradiction |
| Q27 A projection of an unopened pair | L14, L17 | Refused (run here) | S8.4: admission by type with a live parent, beside the present one |
| D32 A library with no example in scope | L13, L16, L22 | Fifteen modules, four registrations (pinned by V5) | E3, after B6, V7 and P6 |
| Q25 Allocation in recursive steps | L8, L15 | Specified; refused by name in V7 | After V7 |
| Q26 A theorem about a fragment | L15 | Per accepted query | After E3: the translation as a Lean function |

### L23 applied to the decisions this round changes

| Decision | Original assumption | What is known now | Outcome |
| --- | --- | --- | --- |
| D41 the claims commands | One command reports and, where the generator is imported, generates | The later declaration hides the earlier (run) | **Revise:** two names; inspection has no effect |
| D41 generation | One request, all claims | Independent halves gave no independent upgrades | **Revise:** requests accumulate, with checked reuse |
| D41 the returned theorem | The strongest available | Its type can change when evidence is imported | **Revise:** explicit requests; strongest for interactive use |
| L19 `SchedProgress` | A necessary condition, kept as a diagnostic (REPORT-B5, proposal 2) | Not necessary either (run) | **Retire** as a condition |
| D32 counts | Four counts by one rule | Two rules measure different things | **Revise:** two labelled measurements and two origins |
| Q24 `Completes` | The class every search theorem assumes | False for a pair; needed only where the conclusion is untyped | **Revise:** scoped simulation and typing as the target; `Completes` derived for flat types |
| Q24 `TypedInstance` | A class beside typing (step P5's brief) | One instance, from typing | **Retire** the class; keep the lemma |
| Q27 products | A column per number leaf of a pair (REPORT-S7 F7) | A pair operand has no linear meaning; a projection is a number reference | **Revise:** projections only, on demand |
| D36 the public vector | A vector over the raw columns | Expansion appends the solver's remaining vector | **Retain**, with the prefix as the guarantee |
| D34 the scrutinee | Perhaps read as a `let` (step V6's brief, second route) | The rule needs none | **Retain** the case as a case |

## 74. Step B6 (TASK-B6.md): one interface for claims, stable under imports and later evidence

Complete (B6.1–B6.6); `doc/reports/REPORT-B6.md`. Inspection has no effects; derivation adds what is newly available; a theorem is asked for by the relation wanted; coverage is derived at any schedule from that schedule's registered facts.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| B6.1: one assembling theorem | D41 (Y1, Y3, H2) | `Correct.of_claims` (`PairRoute.correct_of_claims` removed); `B6Tests` §H2 |
| B6.1: inspection apart from generation | D41, L22 (Y2, O1) | `#logic_claims` (`Capability.lean`), `#logic_derive_claims` (`PairGen.lean`); `B6Tests` §O1 (`#pure_check`) |
| B6.2: claims that grow; reuse checked; rollback | D41, L20, L22 (Y4, Y5, O2–O4) | `checkReuse`, `declOriginExt`, rollback of env and messages (`PairGen.lean`); `B6Tests` §O2, §O3, §O4 |
| B6.3: a theorem of a named type | L20 (Y6, O5, O6) | `CorrectRequest`, `assembleCorrect`, `logic_correct_reader%`, `logic_correct_for%`, `logic_correct%`; `B6View`, `B6ViewFacts`, `B6ViewAfter`; `B6Tests` §O6 |
| B6.3: slots keyed by specification, view, schedule and scope | D32 (Y7, O10) | `soundKey`, `coveredKey`, `keysUnder`, `coverageAt`, `slotLabel`; `SlotA`, `SlotB`, `SlotAB`, `SlotBA`, `LawsDiamond`, `SlotSurvivor` unchanged |
| B6.4: origins of declarations and registrations; two measurements | D32, L22 (Y8, O7) | `declOriginExt`, `regOriginExt`, `claimMeasure`, `directPremises?`, `countsText`, `@[logic_evidence]`; `B6Tests` §O7; count tests in `PairGenReg`, `V5Client` |
| B6.5: coverage at a schedule from its evidence; the old law retired | L19, D41 (Y9, H1, H3, H4, O8) | `wrapS`, `path_wrap`, `not_sched_wrap`, `default_wrap`, `JDerivation.log_noAtom`, `defaultSchedule_resource`, `defaultSchedule_leaf` (`PathRun.lean`); `covered_of_pairing_at`, `covered_of_pairing_noAtom` (`PairRouteAt.lean`); `@[logic_schedule_fact]`, `scheduleFacts`, `coveredOutcome`; `B6Tests` §O8, §H3, §H4 |
| B6.6: the relation proved apart from the classification | D34 (Y10, O9) | `relationLines`; records in `PairGenReg`, `V5Client` |
| The pair case of the constructor check (P7's F5) | D32 G2 | `checkFaithfulCtorsAt`; `PairSourceGen` (`twoFreeQ` registers `source`); `B6PairEnc` (swapped reads refused) |
| Axioms | L13 | `#print axioms` pins in `PathRun.lean`, `PairRouteAt.lean`, `B6Tests.lean` |

## 75. Step V7 (TASK-V7.md): the emitter for a recursive scrutinee; plain unary recursion

Complete (V7.1–V7.4); `doc/reports/REPORT-V7.md`. Two tests have no instance as written (M3, W6/M2); Fable ruled on both, and the forms tested are recorded in the report.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| V7.1: the dispatch on whether the scrutinee's family depends on the fuel; every premise of `CmpF.caseRec` generated, the first that fails named | D38, Q26 (W1–W3) | `emitCmpF`, `caseNat` (`Cleap/Meta/PairGen.lean`) |
| V7.2: `caseHaz` and three more shapes generated, with their correctness claims | D38, Q26, D41 | L1–L4 (`Cleap/Bridge/V7Tests.lean`; `caseHaz`'s pairing in `CaseRecGen.lean`): `shareHaz_diagonal`, `shareHaz_answers_two`, `failHaz_obs_succ`; M1 `caseHaz_hazard` |
| Soundness alone where completeness is refused, at the meta level | D38 (W5, W6) | M2 (`nestQ`, `nestSrc`) |
| A recursion that allocates in its step, refused by name | Q25 (W4, W8) | M3 (`allocHaz`, `addC`); `recToRef` (`Cleap/Meta/PairTarget.lean`) |
| V7.3: plain unary recursion | D34, Q26 (W7) | `recToRefUnary`; L5 `sixQ.correct`, M6 `sixQ_reads`, `six.toRef_rec` (`Cleap/Bridge/V7Client.lean`); M4 `add3Q`, `shiftQ` |
| V7.4: a second fresh client; the source observations of both clients | D41, D32 | L6 `sixTerm_obs`, `sixQ_obs`, `sixFree_obs` (`V7Controls.lean`); M5 counts |
| Axioms | L13 | M7 pins in `V7Tests.lean`, `V7Client.lean`, `V7Controls.lean` |

## 76. Step P6 (TASK-P6.md): the branch search and the claims off unconditional instantiation

Complete for P6.0 to P6.5; the optional `BranchTerm` for `Prod.L` (J9) not attempted; `doc/reports/REPORT-P6.md`. The branch search, its bound law, the claim statements and the generator assume scoped simulation (`Simulates`) and typing (`TermTyping`); `Completes` stays as the stronger untyped result of the binding-only search.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| P6.0: the census of `Completes` and `Agrees` below the claims (G1, J2) | Q24, D39 | `REPORT-P6.md` §2 |
| P6.1: the bound law over the probe alone (G2, J3) | L16, D39 | `BranchProbe` (`KicsLean/Branch.lean`), `LawfulAlts`, `LawfulAlts.need_le_map` (`KicsLean/AltBound.lean`); generated `T.L.instLawfulAlts` |
| P6.2: the branch interface on `Simulates` and `TermTyping` (G3, J1, J4) | Q24, L14, L17 | `BranchTerm`, `branch_sound`, `branch_instance`, `bchildren_valid`, `covers_step`, `searchP_*`, `searchIStages_cert`; `Transport.simulates` (`KicsLean/BranchTransport.lean`) |
| P6.3: statements and generator, in the same change (G4, I1, I2) | D41, L20 | `Cleap/Bridge/Statement.lean` binders; `T.L.instSimulates` (`Cleap/Meta/Connect.lean`); `claimArg`, `mkAppLate` (`Cleap/Meta/Capability.lean`); audit pins |
| P6.4: a generic client with no `Completes` (G5); the counterexample kept (G6); remaining assumptions (I6) | Q24, J1, J9 | `P6Client.certified`, `sourceSound`, `covered_of_derivation`, `correct`, `g6`, `#reaches` pins, `completesUsers` (`Cleap/Bridge/P6Client.lean`) |
| P6.5: the typed existence as a lemma (J7) | Q24, D28 | `wellTyped_instance`, `wellTyped_instance_untyped` (`KicsLean/SplitComplete.lean`) |
| P6.5: one owner module (J8; I3, I4, I5) | D42 | `Cleap.Std.Prod` (public), `Cleap.Std.ProdCore` (internal), `LiftOwner`; `Cleap/Bridge/ProdOwnerOnly.lean`, `ProdCoreOnly.lean`, `ProdDiamond` |

## 77. Step P7 (TASK-P7.md): a source theorem for a typed pair result

Complete for P7.1 to P7.4 (P7.5, the raw route, not attempted and not recommended); `doc/reports/REPORT-P7.md`. A pair result is paired with its source by the fixed statement over typed answers, with an encoding built from its fields'. No search theorem, raw-answer theorem or conservation is used.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| P7.1: `Ctors` and `Preserves` gain a pair case, the field reads and their law; the `bit` and `nat` cases unchanged (G1, C5; M1 as worded is not expressible, F1) | D32, L15 | `Ctors`, `Preserves` (`Cleap/Bridge/Faithful.lean`) |
| P7.1: the generic pair encoding from the fields', every law from theirs; `Bool` as `bit` (G1, F2) | D32, L14 | `instFaithfulProd`, `encProd_injective`, `encProd_onto`, `encProd_total`, `enc_pair`, `instFaithfulBool` (`Cleap/Bridge/FaithfulProd.lean`) |
| P7.1: step P5's encodings are the registered ones (C1) | D32 | `enc_eq`, `encP_eq` (`Cleap/Bridge/PairSource.lean`) |
| P7.2: `SourceLevel` for two free bits, a repeated hole, a repeated choice (G2) | L15, L17, D41 | `twoFree_source`, `shared_source`, `choiceTwice_source` |
| P7.2: no off-diagonal answer for the repeated hole, at any fuel (G3) | D41 | `shared_no_offDiag`, `shared_not_answer` |
| P7.2: the partial pair `(zero, failed)` (G7, M7) | D41 | `zeroFailed_no_answer`, `zeroFailed_source` |
| P7.2: the mutant with two holes fails against the diagonal (C2) | L15 | `sharedMut_offDiag`, `sharedMut_not_source` |
| P7.3: a generated pair query against `source%` (G4); the typing source's report, `#logic_encoding` and the refused registration pinned (C3, M6) | L15, D39, D41 | `twoFreeQ_source`, `x1_twoFreeQ` (`Cleap/Bridge/PairSourceGen.lean`); REPORT-P7 F5 |
| P7.4: `SourceLevel` for a pair from its fields and their sharing (G5) | Q24, D34 | `SourceLevel.pair_of_joint`, `SourceLevel.pair_indep`, `Glue`, `SourceLevel.pair_share` (`Cleap/Bridge/PairSourceLemma.lean`); `twoFree_source'`, `shared_source'`, `choiceTwice_source'` |
| P7.4: a number and a pair of numbers: the encoding composes, and a generated query's `SourceLevel` (G6) | L14, D32 | `nest_instance`, `enc_nest`, `nestQ_source` (`Cleap/Bridge/PairSourceNest.lean`) |
| Axioms and the generated-code audit (C4) | L13, D29 | `propext` only, pinned; `#audit_generated` pinned in `PairSourceGen.lean` and `PairSourceNest.lean` (F8) |

## 78. Step S8 (TASK-S8.md): a number field of a pair under a constraint, the prototype

Complete (S8.0 to S8.5); `doc/reports/REPORT-S8.md`. Beside the search: two new modules, no definition of the search, the store, admission, validity or a class changed. The valuation X1 asks for is the one the scalar search already builds (the map pinned to the model's numbers, completed by type); the pinning lemmas carry over unchanged.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| S8.0 (Z1): the completion misses `x ≥ 1`; today's admission table for `p.0` and `p` | Q27, L17 | `S8.completion_misses`, `S8.table` (`KicsLean/S8Matrix.lean`) |
| S8.2 (Z3, X1, X2): the pinned model completed by type holds for the branch, meets `ModelCert` at the raw columns, reads every store column as the model, and gives any typed value an instance | Q27, D36, L14, L17, Q24 | `pinnedMap`, `pinnedModel`, `pinnedModel_spec`, `pinnedModel_instance`, `joint_valuation`, `leaf_model`, `joint_of_leaf` (`KicsLean/PairField.lean`) |
| S8.1 (Z2, I1, I2): the joint test; posted through both fields; a model of three | Q27, D36 | `S8.z2`, `S8.i1`, `S8.i1_joint`, `S8.i2`, `S8.i2_instance` |
| S8.2 (I3): through a nested pair | Q27, L14 | `S8.i3`, `S8.i3_joint` |
| S8.3 (Z4, Z5): through an alias in both orientations; the contradiction | Q27, D36, D37 | `S8.z4`, `S8.z4_represented`, `S8.z4_joint`, `S8.z4_leaves`, `S8.z5` |
| S8.4 (Z6, X5): admission by type with a live parent; agreement where the path is opened; the reading laws | Q27, D37, L17 | `LiveT`, `liveTB_iff`, `LinAtom.refsOKT`, `reach_liveT`, `liveT_reach_of_opened`, `LinAtom.refsOKT_of_refsOK`, `LinAtom.refsOK_of_refsOKT`, `liveT_decodes`, `liveT_canon_value`; `S8.z6` |
| S8.4 (Z7): a projection of an unopened pair; the store through X5 by opening | Q27, D36 | `holds_open_iff`, `open_one`; `S8.z7` |
| S8.4 (Z8, X8): a dead parent has no live field; X8 vacuous without sums | Q27, Q21 | `LiveT.parent`, `typeCodeOf_prod_parent`; `S8.z8` |
| S8.5 (X7): a pair-valued operand refused, with its message | Q27 | `S8.refusalT`, `S8.s85` |
| The new modules on the migration list; axioms pinned | L13, A1 V6 | `scripts/check-classical.sh`; `#print axioms` pins in both modules |

## 79. Step E3 (TASK-E3.md): a library a client can import with no example in scope

Complete (E3.0 to E3.4); `doc/reports/REPORT-E3.md`. Declarations moved verbatim under their old names (H3); no statement changed. The generator's closure holds no module of the test tree, no closed query and no registration.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| E3.0: the closure pinned (150 modules, 13 of the test tree, at the start) | H6, D32 | `closure`, `testTree` (`Cleap/Bridge/PairRouteClient.lean`) |
| E3.1: the lifted number type, `Bool`'s lift, the shared addition, ground numbers and root valuations, the registered encoding, below the examples | H1, H4, H5, D42 | `Cleap/Std/Peano.lean`, `Cleap/Std/Bool.lean`, `Cleap/Std/Add.lean`, `Cleap/Std/Ground.lean`, `Cleap/Bridge/Encoding.lean` |
| E3.2: the pairing theory on the foundations; the three edges of REPORT-V5 F1 removed; examples import the library | H2, H7, L16 | `Cleap/Bridge/PairCase.lean`, `Cleap/Bridge/PairRecRules.lean`, `Cleap/Bridge/PairCheckedEx.lean`; imports of `PairComplete`, `PairLetF`, `PairChecked`, `PairRoute` |
| E3.3: the ratchet at zero (C1); no module under `Cleap/Tests/` in the closure (C2; `KicsLean.Tests` stays, REPORT-E3 F8) | H6 | `debt` = `([], 0)` and `testTree`, pinned and asserted; the I2 list (`PairRouteClient.lean`) |
| E3.4: the clients in isolation (C3) and in company (C4) | D32, L22 | `Cleap/Bridge/E3Census.lean` (`#e3_record`, `#e3_check`), `E3Isolation.lean`, `E3CompanyV5.lean`, `E3CompanyV7.lean` (`scripts/gen-e3-company.py`, `--check` in `scripts/test-checks.sh`); C3 compared with the census on `main` before the step (REPORT-E3) |
| H8, C8: one owner of the lifted bits; a second derivation refused | D42 | `liftOwners` (`Cleap/Meta/Connect.lean`), `Cleap/Std/Bool.lean`, `Cleap/Bridge/ExtractTests.lean`; `BoolOwnerTests.lean`, `BoolOwnerNoImport.lean` |
| C7: both families of tests and both clients in one module, one audit of generated code | D29, L13, L3 | `Cleap/Bridge/AuditAll.lean`; `Val.num?_le`, `PairComplete.le_totN`, `encN_onto`, `PairSound.eq_ofNat_of_num?` proved by induction on a number (REPORT-E3 F11) |
| H9: status note corrected | D32 | `Cleap/Bridge/PairSourceGen.lean` |
| C5: pins changed, each with its cause; C6: migration list | L13, A1 V6 | `B4Tests.lean` (`e12.sound`'s record), `Cleap/Tests/Audit.lean` and `Cleap/Bridge/Axioms.lean` (half-pins retired), `doc/CHECKS.md` C5; `scripts/check-classical.sh` |

## 80. Design round after steps B6, V7, P6, P7 and S8 (`doc/REVIEW-P7-S8-V7-P6.md`) → planned verification

The parts now agree on what a successful answer means; the remaining risk is in how they compose. This round keeps the architecture and sets the next integration target as a constrained pair returned by the running search. It records two obligations that come before extending the generators: field laws under a non-empty scope (Q24), and a discovery proof that survives opening a pair at a post (Q27). It also records the plan for allocation in recursive steps (Q25), the product encoding's fourth law and the decoder by binder name (D32), one valuation for every typed value at a witnessed leaf (D36), schedule evidence and its transfer (L19), names at a schedule (D41), and ownership where instances are selected (D42). Step E3 is not done yet; its brief is revised and it starts now.

Two claims of the review were run on Lean 4.25.0 at `e82cb18` before they entered the design.

- **Opening a pair at a post breaks the derivation's invariant.** For a number term that posts `p.0 ≥ 1` on an unused pair root and returns zero, `N.L.roots` is empty, and `RootsIn` fails for the map after the opening (`roots_nil`, `not_rootsIn`; `doc/TASK-S9.md`, Z1).
- **Gluing doesn't detect sharing.** `Glue` holds between a field and itself whenever its value is determined, whatever it reads (`glue_const`, no axioms; `doc/TASK-P9.md`, G1).

Confirmed by reading: `erase_good` and `realize_good` are stated at the empty scope only; a claim at another schedule is named by the schedule's last component; `GoodAtEveryFuel` is stated with the untyped goodness; the note in `Cleap/Bridge/PairSourceGen.lean` still says the pair encoding is refused, and it registers. Not run: the argument about keeping one valuation when fuel is raised (step P9, J1), the reordered proof of the rule for a recursive scrutinee (step V8, L1), and the counterexample to transfer of leaf progress by credit alone (step B7, H3; `unknownSched_no_leaf` on `main` is the same solver). The library builds here; the generator's module does not, until step E3. Sections 81 to 85 are reserved for steps S9, P8, P9, V8 and B7; 79 stays reserved for E3.

| Decision or question | Requirements | Evidence today | Planned |
| --- | --- | --- | --- |
| D32, D42 The library boundary | L13, L16, L22 | Fifteen modules and four registrations in a client's closure; the lifted bits derived twice | E3 (revised): one derivation; both client families in one environment; one audit |
| Q27 The transition at a post | L17, L19 | `open_one` beside the search; the invariant fails after an opening (run here) | S9.1: one operation that prepares a post; S9.2: the enlarged universe; S9.3: the switch; S9.4: a scalar term with projections, nested and aliased |
| Q24 Field laws at every scope | L14, L16 | Stated at the empty scope (read) | P8.1, P8.3: the stronger laws; a pair built below a choice |
| Q24, Q27 A constrained pair through the search | L14, L17 | A valuation at a checked leaf (S8); typed source theorems (P7); neither through the stream | P8.2, P8.4, P8.5: the product's branch operations; `(x, x)` under `x ≥ 1`; alias; contradiction |
| D41 Three statements for a pair | L15, L17 | One model at a leaf | P8.6: source soundness and coverage each on its own |
| Q24 A source rule with shared and private parts | L15, L17 | Two lemmas and one direct proof (P7); `glue_const` (run here) | P9.1 to P9.3: locality over read sets, merging by roots, the environment rule |
| Q24 Rules above a pair | L15 | The target assumed to be a pair at every fuel | P9.4: a choice between pairs, a guarded pair, a pair cut by fuel |
| Q25 Support indexed by fuel, stable identity | L8, L15 | Refused by name (V7); an argument, not run | V8.1: the reordered proof of the present rule; V8.2 to V8.4: the indexed rule, a swap counterexample, one allocating recursion by hand |
| D34 A telescope of fixed parameters | L16 | At most one | V8.5, optional |
| D41 Names at a schedule | L22 | The last component (read) | B7.1 |
| L19 A proof that a program posts no atom; transfer of schedule evidence | L19, L24 | One hand line; two facts per schedule | B7.2, B7.3 |
| Q24 Goodness on the split interface | L16 | Stated with the untyped goodness; delayed application (read) | B7.4 |
| D32 A statement read by binder name | L22 | By position, through one function | B7.5 |
| D42 Ownership where instances are selected | L16 | A second derivation refused | B7.6 |
| Q24 The binding search | L14 | 48 theorems still take the untyped class | B7 lists the facts each uses; the migration is later |

### L23 applied to the decisions this round changes

| Decision | Original assumption | What is known now | Outcome |
| --- | --- | --- | --- |
| Q27 the switch for projections | Change admission, carry openings in the child, reuse `open_one` (REPORT-S8 §3) | The derivation's invariant on roots fails after one opening (run) | **Revise:** enlarge the fixed universe; one operation prepares a post; scalar result first |
| Q24 field laws | Goodness kept at the empty scope suffices | A pair below a choice has fields good at an extended scope | **Revise:** laws at every scope for composable fields |
| Q24 gluing | "The fields don't share" (REPORT-P7 F3) | A property of the answer relation; holds for a field with itself (run) | **Revise:** proved from disjoint read sets as one sufficient condition; the general rule has shared and private parts |
| Q25 support | One finite set of roots at every fuel | Believed false for an allocating step (REPORT-V7 F4) | **Revise:** indexed by fuel, with identity by source location and invocation path |
| D34 the halves | Perhaps internal, since no surface query separates them (REPORT-V7 P1) | They answer different client questions | **Retain** both as public requests |
| D41 names at a schedule | Full name only when the short one is ambiguous (REPORT-B6, proposal 4) | Names would depend on unrelated imports | **Revise:** always the full name, except at the stated schedule |
| L19 transfer | Evidence transfers along stage-wise domination (REPORT-B6 F4) | True for resources; false for leaf progress with another solver | **Revise:** two transfer rules |
| D32 reading a statement | Positions kept in one place (step P6) | A change of binders still shifts them | **Revise:** a checked decoder by name |
| D36 the witnessed leaf | A pair's witness and the store's model are combined | The search already builds one valuation for any typed value | **Retain** the certificate; record the one valuation and its quantifiers |

## 81. Step S9 (TASK-S9.md): the transition at a post, opening a pair without losing the discovery proof

Complete (S9.0 to S9.4); `doc/reports/REPORT-S9.md`. One operation prepares a post; the search, the refusal report and the derivation use it; the derivation's universe holds the roots of the posted atoms' references. `Certified`, `ModelCert` and every statement of `Cleap/Bridge/Statement.lean` are unchanged.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| S9.0 (Z1, I1): the term's roots are empty; the opened map is outside them; the old size bound fails; today's refusal pinned | Q27, D36 | `S9.roots_nil`, `S9.not_rootsIn`, `S9.old_bound_fails`, `S9.i1_old` (`KicsLean/S9Matrix.lean`) |
| S9.1 (X1, X2): one operation that prepares a post, top-down, through representatives | Q27, D36, D41 | `prepareID`, `prepareRefs`, `preparePost`, `Prep` (`KicsLean/Prepare.lean`) |
| S9.1 (X3, Z2): valid result, valuations kept both ways, references reachable, extension, idempotence; agreement with today's admission | Q27, L17, D37 | `prepareID_spec`, `prepareRefs_spec`, `preparePost_spec`, `preparePost_idem`, `preparePost_of_refsOK`, `preparePost_refused`; `S9.z2_cases` |
| S9.1 (X4, I6): no branching; the walk's cost and the openings, apart from nodes | Q27, Q20 | `prepareCost`, `Prep.openings`, `S9.t_branching`; `S9.i6` |
| S9.2 (X5, X6, Z3): the enlarged universe, the invariant and the size bound under opening; `N.L.roots` unchanged | Q27, D36, Q20 | `univRoots`, `roots_sub_univRoots`, `refs_sub_univRoots`, `DInv.roots`, `dstep`, `size_le`, `derive_aux` (`KicsLean/Derive.lean`) |
| S9.3 (Z4): the switch, in one change: the child of a post, refusal and its reasons read `preparePost`; S1–S4, witnessed labels, `searchIStages_cert`, `Certified.of_good_typed` unchanged in statement | Q27, D36, D37, L19 | `bchildren`, `refusedP`, `refusalOf`, `refusalOf_deadField_iff`, `refusalOf_wrongType_iff`, `bchildren_valid`, `covers_step` (`KicsLean/BranchSearch.lean`) |
| S9.3 (Z5): the derivation from success and the run theorems, with legality stated through `preparePost` | Q27, D36, Q20 | `RefsLegal`, `RefsLegal.of_refsOK`, `RootRefs.legal`, `LegalS.refsLegal`, `derivation_of_semA_legal` |
| S9.3 (X8): the walk succeeds on a path of single-constructor parents; a number's field stays dead; a pair operand stays a wrong type | Q27, Q21 | `SolePath`, `decision_sole`, `prepareID_ok_of_solePath`, `preparePost_ok_of_solePath` (`KicsLean/PairField.lean`); `S9.i4` |
| S9.4 (Z6, I2): the brief's term: derivation at every valuation, the run, the witness's reading | Q27, L14 | `S9.derivation_of_guards`, `S9.z6_derivation`, `S9.z6_run`, `S9.z6_witness`, `S9.i2` |
| S9.4 (I3): the leaf refuted | Q27 | `S9.i3` |
| S9.4 (Z7): nested, and through an alias in both orientations | Q27, D37 | `S9.z7_nested`, `S9.z7_alias`, `S9.z7_alias'`, `S9.z7_derivation` |
| S9.4 (Z8): two projections in one atom, and in two atoms | Q27 | `S9.z8_one`, `S9.z8_two`, `S9.z8_second`, `S9.z8_derivation` |
| I5: records, K7 and the benchmarks of REPORT-C3b | L19 | Unchanged: every pin builds; one module-closure pin gains `KicsLean.Prepare` (`Cleap/Bridge/PairRouteClient.lean`) |
| The new modules on the migration list; axioms pinned | L13, A1 V6 | `scripts/check-classical.sh`; `#print axioms` pins |

## 82. Step P8 (TASK-P8.md): a constrained pair through the running search

Complete (P8.1 to P8.6); `doc/reports/REPORT-P8.md`. `(x, x)` under `x ≥ 1` runs through the witness stream and is certified, source-sound and covered at the default schedule, each from the general theorems at the product type. One pinned test changed (I5: a pair-valued query is now certified, `ClaimsTypingTests` W4).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| P8.1: `erase_good` and `realize_good` at every scope; the closed laws as corollaries (G1, M1) | Q24, L14 | `BranchTerm` (`KicsLean/Branch.lean`), `BranchTerm.erase_good_nil`, `BranchTerm.realize_good_nil`; transport `Transport.branchTerm` (`KicsLean/BranchTransport.lean`); I1 `i1_erase`, I2 `i2_not_closed` (`Cleap/Bridge/PairRunP8.lean`) |
| P8.1: a hole has no atom guard, a law of `BranchTerm` (beyond the brief; Fable's ruling, REPORT-P8 F2) | Q24, D36 | `BranchTerm.noAtom_hole`; instances for `N.L`, `Bool.L`, by transport |
| P8.2: the product's branch probe (left then right), erasure, realisation, joint meaning, and every law of `BranchTerm` (G2, M2, M4) | D42, D36, Q24 | `bprobe`, `bseq2`, `erase`, `realize`, `semA`, `instBranchTerm` (`Cleap/Std/ProdBranch.lean`, exported by `Cleap.Std.Prod`) |
| P8.2: `LawfulAlts` for pairs from step P3's bound (M3); `LawfulBProbe` for pairs (the run theorems' premise) | L19, Q20 | `instLawfulAlts`, `instLawfulBProbe` (`ProdBranch.lean`) |
| P8.2: the owner's modules include the branch module; instances seen with the public module (I6) | D42 | `liftOwners` (`Cleap/Meta/Connect.lean`), `scripts/check-owner-imports.sh`; `Cleap/Bridge/ProdOwnerOnly.lean` |
| P8.3: the scope test: a child-field hole beside a guarded field below a choice; good after erasure and realisation; certified; its run (G3) | Q24, D41 | `scopeT`, `scope_erase_good`, `scope_realize_good`, `scope_certified`, `scope_round`, `scope_answers` |
| P8.4: `constrainedPair` certified (G4); a witnessed round; one valuation at every witnessed entry with both fields `k ≥ 1` (G5, M5); the raw vector (I3); a model `x = 3` (I4) | D41, D36, L17 | `cp_certified`, `cp_round1`, `cp_witnessed_model`, `i3_raw`, `i4_three` (`joint_of_leaf`) |
| P8.5: through the alias, atom on either side (G6); against a contradiction (G7) | Q27, D37, D41 | `unify_semA`, `unify_witnessed`, `unify_same`, `unifyX_round2`, `unifyY_round2`; `contra_semA`, `contra_no_witness`, `contra_round2` |
| P8.6: source soundness, coverage and correctness of `constrainedPair` against `(n, n)`, `n ≥ 1`, through the registered pair encoding (G8, M6, M7) | D41, D32, L15 | `cpS_obs`, `cp_sourceSound`, `cp_covered`, `cp_correct` (`Cleap/Bridge/PairRunP8Source.lean`) |
| Axioms | L13 | `propext` and `Quot.sound` at most, pinned in `ProdBranch.lean` and `PairRunP8Source.lean` |

## 83. Step P9 (TASK-P9.md): the source rule for a pair with shared and private bindings, by hand

Complete (P9.1 to P9.5); `doc/reports/REPORT-P9.md`. New modules only; no statement of step P7 changed. The rule fixes one realisation of the shared bindings, lets each field extend it, merges the extensions by roots, and hides the bindings after pairing.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| P9.1 (G1): `Glue` holds between a determined field and itself; an instance reading one shared bit | Q24, D34 | `glue_const` (`Cleap/Bridge/PairFrame.lean`); `glue_bit`, `bc_reads_root` (`Cleap/Bridge/PairFrameTests.lean`) |
| P9.1 (G2, J2): read sets of roots with their subtrees; locality of numbers, bits, generated numbers and pair terms | L17, D41 | `AgreeRoots`, `Reads`, `reads_N`, `reads_B`, `BSupp`, `reads_TN`, `reads_mk`, `agreeRoots_val` |
| P9.1 (G2, J3): the merge by roots, coherent and well-typed; on valuations from roots, the merged root assignment | L17, D41 | `merge`, `merge_ok`, `merge_left`, `merge_right`, `merge_val` |
| P9.2 (G3, J1, J4): two monotone fields whose read sets overlap only on agreed roots merge; disjoint read sets give `Glue` | Q24, D34 | `Mono`, `MergeOn`, `MergeOn.of_reads`, `MergeOn.glue`, `glue_of_disjoint` |
| P9.2 (C5): projections of one pair root refused by G3, paired by G4 | Q24, D41 | `c5_refused`, `c5_source` |
| P9.3 (G4, J5, J6): the environment rule over a telescope of shared bindings and an extension relation | D34, D41, Q24 | `Binds`, `lets`, `DerivesB`, `obs_lets_pair_iff`, `SourceLevel.env_rule`, `MergeExt`, `extSame`, `extAgree`, `extAny`, `merge_of_mergeOn`, `merge_same`, `merge_of_glue` (`Cleap/Bridge/PairEnv.lean`) |
| P9.3 (G5, J8): the old lemmas and `nestQ` from the rule, statements unchanged | D34 | `pair_indep_env`, `pair_share_env`, `nest_rule`, `nestQ_source_env` |
| P9.3 (C1 to C3): four observations; eight with a private unknown in one field; a failing unused binding | D41, Q24 | `c1_four`, `c1_not_indep`, `c1_not_conflated`, `c2_eight`, `c3_source`, `c3_no_total` (`Cleap/Bridge/PairEnvTests.lean`) |
| P9.4 (G6, J7): a choice between two pairs, a guarded pair, a pair cut at small fuel | D34, Q24 | `SourceLevel.choice_rule`, `SourceLevel.guard_rule`, `answers_shift`, `SourceLevel.of_shift`, `cutP_source` (`Cleap/Bridge/PairOutside.lean`) |
| P9.4 (C4): two observations; the distributed target refused, `(0, 1)` named; one shared choice root pairs | D41 | `c4_two`, `c4_distributed_refused`, `c4_shared_source` |
| P9.5: raising fuel by a new valuation claims a false joint answer (J1) | L17, Q24 | `j1_counterexample` |
| Axioms (C6) | L13 | pinned in each module; `propext`, at most with `Quot.sound` |

## 84. Step V8 (TASK-V8.md): support indexed by fuel and stable identity, from a reordered proof

V8.1 to V8.4 complete, V8.5 (optional) not done; `doc/reports/REPORT-V8.md`. No existing rule's statement changed; the generator is untouched and still refuses an allocating step. One deviation, recorded: L2 has no monotonicity or region premise on the family, because the reordered proof needs none (REPORT-V8 F2).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| V8.1: `CmpF.caseRec`'s statement by the reordering H1; H2's three facts as lemmas | D38, L8 (H1–H3) | L1 `CmpF.caseRec_reordered`, `sel_move`, `sel_pred_supp`, `case_raise_zero`, `case_raise_succ` (`Cleap/Bridge/CaseRecIndexed.lean`); M4 `reproveByL1`, `caseHaz_paired_L1`, `caseHaz_correct_L1` (`Cleap/Bridge/V8Tests.lean`) |
| V8.2: a recursive scrutinee with support indexed by fuel; `CmpF.caseRec` as the constant case | Q25, D38 (H4) | L2 `CmpF.caseRecX`, `CmpF.caseRec_of_caseRecX` |
| V8.3: stable identity, site by site: exposed sites, stable IDs and types, kept meaning; the term order gives both | Q25, L8 (H5, H6) | `Exposes`, `Exposes.approx`, `StableIds`, `KeepsMeaning`, `stableIds_of_refines`, `keepsMeaning_of_refines` (`Cleap/Bridge/StableIdentity.lean`) |
| V8.3: inclusion is not identity: a swap with equal exposed sites fails pairing | Q25 (H5) | L3 `swapT_exposes`, `swapT_not_keepsMeaning`, `swap_premises`, `swap_case_not_cmpF` |
| V8.3: stability of an allocating family; every exposed site typed | Q25 (H5, H6) | L4 `allocT_stable`, `allocT_exposes_typed` (`Cleap/Bridge/AllocRec.lean`); M3 `m3_sites`, `m3_table`, `m3_kept`, `m3_sibling` |
| V8.4: a recursion over a supply: reference form, regions by path suffix, the rule with a read set indexed by fuel and supply | Q25, D38, L15 (H4, H6) | `recGS`, `recLS`, `recLS_mono`, `Fresh`, `suffix_disjoint`, `CmpF.recNatS`, `Snd.recNatS` |
| V8.4: one allocating recursion paired by hand; uniform support fails | Q25, D34, L15 | L5 `allocHazV8_paired`, `addCxx_cmpF`, `allocBody_cmpF`; L6 `allocT_not_uniform`, `allocT_no_uniform_X`; M1 `m1_histories`, `m1_each_observed`; M2 `m2_diagonal`, `m2_both`; M6 the pinned refusal of `allocHaz` |
| Axioms | L13 | Pins in each new module: L1, L2, `CmpF.recNatS` `[propext]`; L3, L4, L5, L6, `caseHaz_correct_L1` `[propext, Quot.sound]` |

## 85. Step B7 (TASK-B7.md): finishing the claims interface

Complete (B7.1 to B7.6); `doc/reports/REPORT-B7.md`. No claim registered before the step was dropped or changed its statement; the pins that moved are listed in the report under O9.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| B7.1: a claim at another schedule named by the schedule's full name (`q.covered_at.<schedule>`, `q.correct_at.<schedule>`) | D41, L22 (Y1) | `claimNamesAt` (`Cleap/Meta/PairGen.lean`); O1 `Cleap/Bridge/B7Names.lean`, O2 `B7NamesOne.lean` (schedules in `B7FastA.lean`, `B7FastB.lean`) |
| B7.2: `q.noAtom` generated when a resources-only route needs it, by structural rules; an atom refuses with a reason | L19, L24 (Y2) | `solveNoAtom`, `emitNoAtom` (`PairGen.lean`), `Cleap/Bridge/NoAtomRules.lean`; H4 `B6Tests.lean`, O3 `B7Base.lean` |
| B7.3: transfer of schedule evidence: resources by eventual domination, leaf progress by a solver that carries success | L19 (Y3) | `ResourceProgress.mono`, `SolverCarries`, `LeafProgress.transfer`, `LeafProgress.mono_sameSolver` (`Cleap/Bridge/PathRun.lean`); H3 `credit_alone_fails` (`B7Base.lean`) |
| B7.4: goodness at every fuel at `Simulates.Good []`; stated bridges `T.L.good_untyped`; delayed application removed | Q24, L16 (Y4) | `KicsLean/Capability.lean`, `Cleap/Meta/Connect.lean`, `Cleap/Meta/Goodness.lean`, `Cleap/Meta/Typing.lean`, `Cleap/Bridge/PairRouteAt.lean`; H5, O9 `B7Goodness.lean` |
| B7.4: what the binding search uses of `Completes`, per theorem | Q24, L14 (Y5) | `Cleap/Bridge/B7BindingSearch.lean` (45 theorems, pinned) |
| B7.5: claim statements read by binder name, one checked decoder per family (interface version 1) | D32, L22 (Y6) | `decodeStatement`, `rebuildStatement`, `claimFamilies` (`Cleap/Meta/Capability.lean`); O4 to O6 `B7Decode.lean` |
| B7.6: selected claim instances recorded; owner and probe checked; internal product core imported only by its owner | D42, L16 (Y7) | `checkSelectedInstances`, `#logic_instances` (`Capability.lean`); O7 `B7Owners.lean`; O8 `scripts/check-owner-imports.sh` (CO1, `doc/CHECKS.md`) |
| B7.6: reusable evidence by annotation, counted once | D32 (Y8) | `@[logic_evidence reusable]`, `#logic_evidence_census` (`Capability.lean`); `B7Evidence.lean` |
| B7.6: wording for a pair result and for the depth of the constructor check; one encoder for pairs | D39, D32 (Y9, Y10) | `Typing.lean`, `faithfulCheckDepth` (`Capability.lean`); O10 `PairSourceGen.lean`; `PairResultRun.lean`, `PairSource.lean` (migration equalities) |

## 86. Step E4 (TASK-E4.md): one inventory of modules; an audit that notices what it wasn't shown

Complete (E4.1 to E4.5); `doc/reports/REPORT-E4.md`. No statement changed; nothing renamed.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| E4.1: one category per module (runtime, source, generator, reusable bridge, example, fixture); library lists apart from the rest | D29, D32 (H1, H2, H5) | `Cleap/Meta/Inventory.lean`, `Audit/Inventory.lean`; `Audit/InventoryTests.lean` (H2, H5, sorted lists) |
| E4.2: import table per pair of categories; one excepted edge until E4.5 | D32, L13 (H3, H13) | `mayImport`, `exceptedEdges`, `check`; `lake exe inventory` (`Audit/InventoryMain.lean`, CI1); C1–C3, C12 in `InventoryTests` and `scripts/test-checks.sh` §4 |
| E4.3: the audit's coverage compared by name with every production module's generated names; fixtures in no production environment | D29 (H6, H7, H8) | `lake exe coverage` (`Audit/Coverage.lean`, CI2), `coverageGaps`; `Cleap/Bridge/AuditAll.lean` (one job, 1904 declarations, 6172 proofs); C4, C6 in `test-checks.sh` §5, C5 in `InventoryTests` |
| E4.3b: R9 on the main environment, with permanent test subjects; R1–R8 on the library list, metaprograms' R2/R6 waived; declared fixture axioms checked | D29, L15 | `Audit/Main.lean` (`loadInventory`, `exactRoots`, `applyWaiver`, `checkFixtureAxioms`, R10); `Audit/ExceptionData.lean` (`deliberate`, `fixtureAxioms`) |
| E4.4: structural walk = generated names plus the library list; evidence = not library list and not toolchain | D32, L16 (H9, H10) | `inGeneratedScope` (`Cleap/Meta/Audit.lean`), `isLibrary`, `libraryRoots` (`Cleap/Meta/Capability.lean`); C8 `Cleap/Bridge/E4Boundary.lean`, C7 `Cleap/Bridge/E4Tests.lean` |
| E4.4: four library proofs re-proved structurally for the new walk | L16 (H10) | `scopedInB_sound` (`KicsLean/WellScoped.lean`), `eq_ofNat_of_num` (`Cleap/Bridge/PairChecked.lean`), `num_encNat` (`Cleap/Bridge/Encoding.lean`), `Val.succ_ne_self` (`Cleap/Source/Value.lean`) |
| C10, H12: explicit expected types of both clients' public claims | D32, L22 | `#e4_expect` (`E4Tests`); `E3Census` kept |
| E4.5: the runtime's numeral in a runtime module; no test tree and nothing outside the library list in the generator's closure | D32 (H1, H11) | `KicsLean/Numerals.lean`; C9 `PairRouteClient.testTree`, `notLibrary` (both `[]`) |

## 87. Step NEG1 (TASK-NEG1.md): evidence for two polarities, the laws in Lean

Complete (NEG1.1 to NEG1.5); `doc/reports/REPORT-NEG1.md`. No search, solver, attribute, command or syntax; every theorem of the definitions module depends on no axiom.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| NEG1.1: `Evidence Γ` (positive and negative propositions on valuations, disjoint at every admissible valuation: coherent and well-typed in `Γ`); `and`, `or`, `~` | D43, D39 (W1, W2; L1) | `KicsLean/Negation.lean` (`Admissible`, `Evidence`, `and_disjoint`, `or_disjoint`, `not_disjoint`) |
| NEG1.2: involution and both dualities as equalities of evidence; an undetermined goal leaves `P ∨ ~P` and `P ∧ ~P` undetermined | D43, L22 (W3, W4; L2, L3) | `not_not`, `not_and`, `not_or` (`rfl`), `undet_em`, `undet_contra`, `contra_pos_false`; at Fred: `fred_em_contra` (`Cleap/Tests/Negation.lean`) |
| NEG1.3: soundness against a source proposition, preserved; exactness; the two completeness halves apart; completeness under `~` with stability as a hypothesis; the split of a refuted conjunction; the rejected reading of `~` | L15, D41, D43 (W5–W8, W10, W11; L4–L7) | `Sound.and/or/not`, `Exact.and/or/not_neg`, `PosComplete`, `NegComplete`, `posComplete_not_iff`, `negComplete_not_iff`, `PosComplete.not_neg`, `ofPos_not_negComplete_iff`, `neg_and_of_refuted`, `NegComplete.and`, `weakNot_swap_fails`, `weakNot_involution_fails`; instances `split_needs_completeness`, `refutation_not_neg`, `ofPos_negComplete_all_iff`, `swap_fails` |
| NEG1.4: an open predicate with neither polarity, then refuted after growth; `Even` exact, `Even 3` refuted by inversion | D43, L4, L15 (W8, W9; L8–L10) | `extend`, `extend_keeps`, `Sound.extend`, `consistent_of_sound`; `bird_fred_undet`, `bird_sound_all`, `bird_sound_tweety`, `bird2_fred_neg`, `bird2_sound`, `bird2_tweety_pos`, `evenEv_exact`, `even3_neg`, `not_even3` |
| NEG1.5: emptiness is a gap; it refutes with two stated premises | L17, L22, D41 (L11, L12) | `empty_is_gap`; `refute_of_empty`, `PosComplete.refute`, `even3_refuted_by_emptiness`, `emptiness_without_completeness` |
| C1 to C4: axioms pinned per declaration; the scope pair; the coin; no statement about fuel, search, probes or solvers | D24, D43 | `axiomReport`, `scope_pair`, `coin`, `vocabularyReport` (`Cleap/Tests/Negation.lean`); both modules listed in `scripts/check-classical.sh` |

## 88. Design round after step E3, its review and `doc/NEGATION.md` (D43) → planned verification

Step E3 is done; step B7 is under way; steps S9, P8, P9 and V8 are open and unchanged, each with a dated note about what E3 moved. This round keeps the architecture and the priority of the constrained-pair work. It brings D43 and the rewording of the third remark on negation, which PR 172 made in `doc/DESIGN.md`, into the design doc, so the two are identical again; D43 gains its rejected alternatives and requirements. It records step E3's boundary and its limits (D32), the audit's reach and the inventory that is planned for it (D29), and one owner for the lifted bits (D42). Sections 81 to 85 stay reserved for steps S9, P8, P9, V8 and B7; 86 and 87 are reserved for steps E4 and NEG1.

Claims of the two documents that were run on Lean 4.25.0 before they entered the design:

- **The laws of evidence pairs** (`doc/NEGATION.md`). With evidence at one valuation as two propositions that exclude each other: disjointness is preserved by conjunction, disjunction and strong negation; negation is an involution and both dualities hold by `rfl`; an undetermined goal leaves its excluded middle and its contradiction undetermined; soundness against a source proposition is preserved. No axiom. A refuted conjunction splits with a decision of one side. `¬ ∃ y, x = y + 1` is `x = 0`, and `∃ y, x ≠ y + 1` holds for every `x`.
- **The rejected reading of a strong negation.** If the positive meaning of a negation were any proof of the refutation, negating twice gives positive evidence to an open predicate that has no rule (`swap_fails`, no axiom; `doc/TASK-NEG1.md`, L7).

Confirmed by reading at `942cfbc`: the audit's import list is written by hand (`Cleap/Bridge/AuditAll.lean`); the record's notion of library is a list of path prefixes (`libraryRoots`), and the structural check's is another prefix (`Cleap/Meta/Audit.lean`); `KicsLean/OpenAnswer.lean` imports `KicsLean/ReferenceMilestone.lean`. Since step E3 the generator's module and step V5's client build in the drafting environment (134 jobs), which they did not before; the bridge's test tree still does not.

| Decision or question | Requirements | Evidence today | Planned |
| --- | --- | --- | --- |
| D29 Omission from the audit | L13, L22 | One audit over a hand-written import list; 24 claims had never been audited (E3) | E4.3: an inventory by name from the build targets; fixtures apart |
| D32 One inventory of modules | L15, L16, L22 | A ratchet for the generator's closure; a source-dependency script; two prefixes | E4.1, E4.2: categories and an import table; unclassified refused; the source's stronger rule kept |
| D32 Two policies | L22 | One path list for the record; one prefix for the structural walk | E4.4: each reads the inventory with its own rule; the difference in visited declarations reported first |
| D32 The runtime's numeral | L16 | `KicsLean.Tests` still in the closure (REPORT-E3 F8) | E4.5, after S9 and P8 |
| D32 Names that match modules | L16 | Listed in REPORT-E3 F2 | Not planned yet: a change of its own, after the checks |
| D43 The laws | L4, L15, L22 | A scratch file at one valuation (run here) | NEG1.1 to NEG1.3: over a typing context; soundness; three statements apart |
| D43 Open and exact predicates | L4, L15 | The document's examples | NEG1.4: Fred undetermined, then refuted; `Even 3` by inversion |
| D43 An empty search | L17, L22 | The reworded remark in the design | NEG1.5: emptiness shows a gap; it refutes with two stated premises |
| D43 Units NEG2 to NEG6 | L12, L17 | Specified in `doc/NEGATION.md` | After the constrained-pair work |
| Q27, Q24, Q25 | as section 80 | as section 80 | S9, P8, P9, V8, unchanged; B7 under way |

### L23 applied to the decisions this round changes

| Decision | Original assumption | What is known now | Outcome |
| --- | --- | --- | --- |
| The third remark on negation | "No answer" is knowable for finite search spaces; negation as failure is sound in the exhaustive case | An exhaustive search of an open predicate's rules can leave both polarities without evidence | **Revise** (PR 172): emptiness refutes only with a proved implication to a covered success; D43 added |
| D29 the audit | One audit over the modules that have generated code | The list is by hand, and 24 generated claims were outside it until E3 | **Revise:** an inventory makes omission a failure |
| D32 library | A list of path prefixes | A record changes when a lemma is refiled; two checks use two prefixes | **Revise:** one inventory, read by each policy with its own rule |
| D32 the client boundary | A property to reach (step E3's brief) | Reached for two clients, as a comparison | **Retain**, with explicit expected types; no claim of independence from imports in general |
| D42 the bits | Derived where needed | Two derivations couldn't be imported together | **Revise** (E3): one owner |

## 89. Design round after steps NEG1, B7, P8, P9, V8, S9 and E4 (`doc/REVIEW-NEG1-B7-P8-P9-V8-S9-E4.md`) → planned verification

All seven open steps are merged. This round keeps the direction and sets the next milestone: one generated query with a constrained pair result whose source meaning, search and displayed answer agree (D41, Q26). It records the status of each step in the decision or question it serves, and the qualifications of the review: what strong negation commits the design to, and the projection theorem that comes before complements (D43); one environment for a pair's source, the guard included (D34); a demand bound for pairs with keys and posts kept apart (Q24); legality per reference (Q27); two obligations for an allocating recursion (Q25); what the audit shows and doesn't (D29, D32); and a scan for instances on owned lifts (D42).

Claims of the review that were run on Lean 4.25.0 at `98c5ab6` before they entered the design:

- **The splitting law.** With sound and negatively complete operands, negative completeness of a strong conjunction is equivalent to the local splitting law (`negComplete_and_iff`); a local weak excluded middle for one side gives the split (`split_of_wem`); negative completeness of a negation against the refutation gives stability (`stable_of_negComplete_not`). No axiom (`doc/TASK-NEG2.md`).
- **Projection can destroy disjointness.** A hidden bit: disjoint at every full valuation, both true at the empty interface (`hidden_bit`). A local hidden in each conjunct: `x = 0` and `x = 1` both satisfiable (`shared_local`).
- **Three readers.** Three Boolean requirements, pairwise feasible and jointly impossible (`three_readers`; `doc/TASK-V9.md`).
- **A mixed atom.** With a number root decided as a successor and a pair root undecided, `n.0 − p.0 ≤ 0` is refused by "all in scope" and by "all through sole constructors", and admitted by `preparePost` with the references in either order; with the number undecided it is refused (`doc/TASK-S10.md`, Z1).

Confirmed by reading: `LegalProbe.probe` still concludes `refsOK`; `cp_derivation` is written by hand and pairs have no `DemandBound` instance; `Supp`'s choice case ranges over every index; the owner check runs on selected instances only. Not run: the review's remarks on a guard that allocates private choices, on bounded support under case and recursion, and on registration omitted by a generator; each is a first test of its brief. Sections 90 to 96 are reserved for steps P10, S10, NEG2, V9, V10, E5 and P11.

| Decision or question | Requirements | Evidence today | Planned |
| --- | --- | --- | --- |
| Q24 A demand bound for pairs | L17, L19 | A hand derivation for one pair program (P8) | P10.1, P10.2: the instance in the owner, by the probe's cases; the derivation from `derivation_of_semA` |
| Q24 Keys and posts apart | L19, L22 | One class with two fields | P10.5: a program where the union over alternatives breaks key consistency and selection at the valuation keeps it |
| Q24 Generated evidence for a pair result | L16, L22 | Typing only; goodness by hand (P8) | P10.3, P10.4: goodness, bound, order, key consistency |
| Q27 Legality per reference | L17, L19 | Every reference in scope; the mixed atom refused by both whole-atom rules (run here) | S10.1 to S10.3: the rule, `LegalProbe` through non-refusal, the generated walk |
| D36 Cost of the walk | L10 | Two counts beside the search (S9) | S10.4: visits and openings apart; no credit policy |
| D41, Q26 The milestone | L15, L17, L19, L22 | `cp_correct` on number roots; `z6_run` for a scalar result | P11: a generated query over a free pair with `p.0 ≥ 1`; universal coverage; the diagonal; the contradiction in three statements; a fresh client; the join with the source |
| D34 A guard as a third reader | L15, L17 | A guard on disjoint roots only (P9); `three_readers` (run here) | V9.1, V9.2: the rule with one final valuation; three negatives |
| D34 The source rule generated | L16 | Applied by hand | V9.3 to V9.5: an emitter for two scalar fields over shared bindings; the guard; registration |
| D43 Splitting; polarity | L4, L22 | Run here at one valuation | NEG2.1, NEG2.2: over a predicate; the equivalence; a registry keyed by source and sign |
| D43 The projection theorem | L15, L17 | `hidden_bit`, `shared_local` (run here) | NEG2.3 to NEG2.5: interface, agreement, the answer relation; three binders |
| D43 Coverage against a specification | L22 | A statement of intent | NEG2.6: vacuity of a self-defined specification; growth of rules |
| Q25 The lift is the model | L15, L16 | By inspection (V8) | V10.1: `IsRecLS`, generated; the pairing at the actual lift |
| Q25 Regions; reachable support | L8, L16 | One region typed by hand; `Supp` over every index (read) | V10.2 to V10.4: suffix regions with an overlap check; a predicate beside `Supp`; read sets by term, fuel and supply |
| D29 What a generator records | L13, L22 | Coverage of registered names (E4) | E5.1: environment additions against records, per generator |
| D42 Instances on owned lifts | L16 | A check on selected instances (B7) | E5.2: a scan independent of claims |
| D32 Classification by purpose; the role table | L22 | By imports; eight families by name, two more by position | E5.3, E5.4 |
| Q24 The binding search | L14 | A census of 42 theorems | Not planned yet: in the census's order |
| D32 Names that match modules | L16 | Listed (REPORT-E3 F2) | Not planned yet: after E5, alone |

### L23 applied to the decisions this round changes

| Decision | Original assumption | What is known now | Outcome |
| --- | --- | --- | --- |
| D43 splitting | A decision of one side is the route (REPORT-NEG1 F4) | It is sufficient; the law itself is equivalent to compound completeness, and weaker routes exist (run) | **Revise:** the equivalence as a lemma; the decision as one route |
| D43 the order of units | Residual disequality is the second unit (`doc/NEGATION.md`) | Projecting each sign can make both true (run) | **Revise:** the projection theorem first |
| D43 the index | A typing context (step NEG1's brief) | Every law uses only the admissible set | **Revise:** a predicate inside, the context as the public form |
| Q27 legality | A second rule for a whole atom (REPORT-S9 F7) | A mixed atom is admitted by the search and refused by both rules (run) | **Revise:** a rule per reference |
| D34 the guard | A rule above the pair, on disjoint roots (step P9) | A guard on the pair's own unknowns is a reader; pairwise merging is unsound for three (run) | **Revise:** the guard gets a field's protection |
| D34 merging | Merge by roots and rebuild descendants (step P9's brief, J3) | Coherence fixes children within arity only | **Revise:** whole subtrees; rebuilding as the special case |
| Q25 support families | Monotone and inside a region (step V8's brief) | The reordered rule asks nothing of the family | **Revise:** no monotonicity; the conditions sit with the producers of the premises |
| Q24 the demand bound | One overestimate serves both uses | A union over exclusive paths is too coarse for key consistency | **Revise:** keys and posts apart |
| D29 coverage | Coverage by name closes the audit's gap | It can't see what a generator never recorded | **Retain**, and add a test of registration |
| D42 the owner check | The instances a claim selects | An unselected global instance can change another client | **Retain**, and add a scan |

## 90. Step P10 (TASK-P10.md): a demand bound for pairs; generated evidence for a pair result

Complete (P10.1 to P10.5); `doc/reports/REPORT-P10.md`. No statement changed; nothing renamed.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| P10.1: `posts_mem` at every scope, as a Prop mixin beside `DemandBound` (Fable's ruling); instances for numbers, Booleans and generated lifts | Q24, L17 (G1) | `KicsLean/DemandScoped.lean` (`DemandBound.Scoped`, `ofRef`); `Connect` emits `instDemandScoped` |
| P10.1: the product's `DemandBound` and `DemandBound.Scoped` in the owner, from the fields'; `roots` (J1), `posts` following selection (J2), `posts_mem` in the probe's order (J3) | Q24, D42, L17, L19 (G1, I3) | `Cleap/Std/ProdDemand.lean` (`instDemandBound`, `instDemandScoped`, `bprobe_mk_post`) |
| P10.2: step P8's derivation from `derivation_of_semA`; the hand derivation kept and equal in conclusion | L17, L19 (G2) | `cp_derivation_semA`, `cp_covered_semA`, `cp_correct_semA`, `cp_derivations_agree` (`Cleap/Bridge/PairRunP8Source.lean`) |
| P10.3: goodness, bound, order and typing generated for a pair result; `Certified` assembled from generated goodness and typing | Q24, L16, L22 (G3, I1, I2) | `Cleap/Std/ProdGen.lean` (`TypedShape`, `good_of_sw`); `Goodness`, `Alts`, `Evidence` accept a pair result; `pairG3` (`Cleap/Bridge/P10Tests.lean`); `hPairRes_good` (`ClaimsTypingTests`) |
| P10.4: key consistency generated for a pair result | Q24, L19 (G3) | `KeyShape (Prod.L α β)`, `mk_keys`, `posts_eq` (`ProdGen`); `Keys` accepts a pair result; `pairG3.keyCons` |
| P10.5: keys and posts apart in meaning: selection at the valuation keeps key consistency, the union over alternatives breaks it | Q24, L19, L22 (G4, G5) | `g4_posts`, `g4_keyCons`, `g5_clash` (`P10Tests`) |
| I4, I5: changed pins listed; the new instances are the owner's; the new generated names audited | D29, D42 | REPORT-P10 F6; `scripts/check-owner-imports.sh`; inventory; `Cleap/Bridge/AuditAll.lean` |

## 91. Step S10 (TASK-S10.md): legality per reference, stated through the preparation of a post

Complete (S10.1 to S10.4; Z5 in the fallback form of I7); `doc/reports/REPORT-S10.md`. `preparePost`, the search, `RefsLegal` and every statement of `Cleap/Bridge/Statement.lean` unchanged.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| S10.1: the rule per reference (X1): each reference a number, in scope or on a path of single-constructor parents; decided with diagnostics (X4, X5) | Q27, L17, L19 | `RefJust`, `AtomLegal`, `AtomRefs.legal`, `atomCheck`, `AtomLegal.of_check` (`KicsLean/Legal.lean`); the walk's report of refused atoms (`atomDiagRef`, `Cleap/Meta/MonoTac.lean`); `S10Tests.z1`, `i1`–`i4`, `i4_order`, the walk on `tX`, `tP` |
| S10.1: the fold (X2, Z2): non-refusal and reachability at a valid branch whose map decides the scope | D41, Q27 | `prepareRefs_ok_of_just`, `AtomLegal.prepare`; `S10Tests.z1_prepare` |
| S10.2: `LegalProbe` through non-refusal (X3, Z3), validity premise; instances; agreement with the old statement | D41, L19 | `LegalProbe`, its `N.L`/`Bool.L` instances, `LegalProbe.ofRef`, `AtomRefs.prepare`, `prepared_eq_of_refsOK`; emitted `T.L.Legal.guard` (`Cleap/Meta/Connect.lean`) |
| S10.2: the bridge re-proved (Z4, I5) | D41, L17 | `LegalS.refsLegal` (`KicsLean/Derive.lean`); every generated legality proof rebuilt unchanged |
| S10.3: a projection as an operand of `atom!`; the walk closes it by evaluation | Q27, L19 | `OpsLegal.proj`, `TermsLegal`, `linOps_lg`; `legalLemmaIdents` (`Cleap/Meta/Legal.lean`) |
| S10.3: S9's terms legal by the walk (Z6); the Z5 term through the lift by hand (I7) | Q27, L17 | `S10Tests.z6_legal`, `tN_legal`, `tAl_legal`, `tAr_legal`, `z6_*` derivations, `z5`, `z5_legal`, `z5_derivation`; surface refusals pinned in `Cleap/Bridge/S10Surface.lean` |
| S10.4: visits and openings apart (X7, I6); one prepared value per post, by agreement (X8) | D36, L10 | `S10Tests.i6`, `i6_search`, `x8` (REPORT-S10 F4: the search evaluates it twice) |

## 92. Step NEG2 (TASK-NEG2.md): signed answers, the projection theorem first; the splitting lemma

Complete (NEG2.1 to NEG2.6); `doc/reports/REPORT-NEG2.md`. No search, solver, attribute, command or syntax; every theorem of both definitions modules depends on no axiom.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| NEG2.1: evidence over a predicate on valuations; `Evidence Γ` the public form; restriction transports soundness, exactness, both completeness halves and stability along inclusion; the witness claim checks an inhabited domain | D43, D39 (Y1, Y3; H1, C2, C5) | `KicsLean/Negation.lean` (`EvidenceOn`, `Evidence`, `restrict`, `Sound/Exact/PosComplete/NegComplete/Stable.restrict`, `assume`, `HasValuation`, `Witnessed`, `not_witnessed_of_empty`, `sound_of_empty`); `c2_empty`, `c2_inhabited`, the C5 section (`Cleap/Tests/NegProjection.lean`) |
| NEG2.2: negative completeness of a conjunction is the splitting law; the weak excluded middle as a second route; both directions of the reverse polarity | D43, L4, L22 (Y4, Y5; H2, H3) | `negComplete_and_iff`, `NegComplete.and_iff`, `split_of_wem`, `wem_of_decision`, `NegComplete.and_of_wem`, `stable_of_negComplete_not`, `negComplete_not_of_stable`, `negComplete_not_iff_stable`; `h3_split`, `h3_decision_is_em`, `h2_iff_instance`, `h2_reverse` |
| NEG2.3: public roots with whole subtrees; agreement; invariant source meaning; gluing admissible valuations; the answer relation, one joint model per answer | D41, D43, D39 (Y6, Y7) | `KicsLean/NegProjection.lean` (`Interface`, `Agree`, `Invariant`, `glue`, `glue_admissible`, `Answer`, `Rel1`, `Rel`, `Public`, `rel_invariant`) |
| NEG2.4: the projection theorem, as disjointness and as evidence over public valuations; its converse; the hidden bit; `x = 3` with `x` public | D43, L15, L17 (Y8; H4–H6) | `relSound_of_sound`, `projection`, `project`, `project_sound`, `projection_converse`, `projection_iff`; `h5_disjoint_full`, `h5_sound_public`, `h5_both`, `h5_no_invariant`; `h6_pos`, `h6_neg`, `h6_disjoint`, `h6_exhaustive` |
| NEG2.5: three binders: a private witness, a source existential, a shared local | D24, D43 (Y9; H7, H8) | `Rel1`, `private_witness`; `EvidenceOn.ex`, `all`, `not_ex`, `ex_neg_iff`, `Sound.ex`, `NegComplete.ex`, `h8_neg_iff`, `h8_one_instance`; `Answer.conj`, `rel1_conj`, `h7_shared`, `h7_apart`, `h7_no_converse` |
| NEG2.6: coverage of independently specified evidence, with domain and rules as parameters; vacuity of a self-defined specification; growth of rules | D41, D43, L22 (Y2, Y10, Y11; H9, H10) | `Covers`, `covers_self`, `project_covers_self`, `Covers.mono`, `AnswersSound.restrict`; `h9_vacuous`, `h9_independent`, `h10` |
| C1, C3, C4: axioms pinned; a registry keyed by program loses a premise, keyed by source keeps it; no statement about fuel, search, probes or solvers | D43, L13 (Y5) | `axiomReport`, `Registry.c3`, `vocabularyReport` (`Cleap/Tests/NegProjection.lean`); both new modules listed in `scripts/check-classical.sh`, the inventory and the roots |

## 93. Step V9 (TASK-V9.md): the source rule for a pair result, generated; a guard as a third reader

Complete (V9.1 to V9.5); `doc/reports/REPORT-V9.md`. New modules, plus one owner instance (Fable's ruling, REPORT-V9 F3); no statement of step P9 changed; `PairGen.lean` and `PairTarget.lean` untouched. The guard is a reader of the realisation, merged jointly with both fields; the emitter applies `env_rule` or the guard rule once, from a closed per-field rule set, and registers the result as `source`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| V9.1 (L1, W2, W3): the environment rule with a guard reader; one final valuation for three readers; `env_rule` as the case of a guard that always succeeds | D34, D41, L15, L17 | `SourceLevel.env_guard_rule`, `MergeExt3`, `merge3_same`, `MergeExt3.of_reads`, `ReadsG`, `readsG_bind`, `MonoG`, `env_rule_of_guard` (`Cleap/Bridge/PairEnvGuard.lean`) |
| V9.1 (L2): `x =:= 0 &> (x, y)` observes the pairs `(0, j)` | D34, Q24 | `guardQ_root`, `guardQ_source`, `guardQ_answers` (`Cleap/Bridge/PairEnvGuardTests.lean`) |
| V9.2 (L3 to L5): three readers pairwise feasible, jointly not, and the joint premise refuses; an independent guard witness; a reversed table gives the anti-diagonal | D34, D41 | `three_readers`, `l3_pairwise`, `l3_none`, `l3_no_merge`, `l4_independent`, `l4_guard_rule_refused`, `l5_antidiagonal`, `l5_refused` |
| V9.3 (W4, W6, W7): per-field rules for every OK valuation (`var`, `pair`, `const`, `priv`, `guard`), scalars whose holes realise every value, the realisation of `free`/`failed` bindings | D34, L16 | `HoleScalar`, `Real`, `FS`, `FC`, `FCA`, `Const`, `GS`, `GC`, `hbs_of`, `hbc_of` (`Cleap/Bridge/PairEnvKit.lean`) |
| V9.3 to V9.5 (L6, L7, W9): `#logic_pair_source q`, one application of the rule, registered as `source`; the shape checked by name | L16, L22 | `Cleap/Meta/PairEnvEmit.lean`; `l6_same`, `shareQ_answers`, `l7_same` (`Cleap/Bridge/PairEnvGenTests.lean`) |
| M1 to M5: refusals naming the shape; the extension per field reported; a failing unused binding; records and axioms; registration on the typed route | L13, L16, L22 | pinned outputs in `Cleap/Bridge/PairEnvGenTests.lean` |
| Owner capability (D42): `TypedShape` for `Prod.L`, so a guarded or chosen pair types | D42, Q24 | `Cleap.Std.ProdInst.instTypedShape`; `#logic_typing choiceQ` |
| M6: the new generated names audited | L13 | `Cleap.Bridge.AuditAll` imports both test modules; global pin re-pinned; `lake exe coverage` |

## 94. Step V10 (TASK-V10.md): an allocating recursion: the lift's equation with its model, regions, reachable support

V10.1 to V10.5 complete; `doc/reports/REPORT-V10.md`. No existing rule's statement changed; the lift allocates as before and `#logic_pairing` still refuses an allocating recursion. One recorded move: `recGS`/`recLS`, `Fresh`, `suffix_disjoint`, `deep` moved unchanged from the example `AllocRec` to the bridge module `Cleap/Bridge/RecSupply.lean`, so library modules can name them (REPORT-V10 F7).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| V10.1: the generated lift of a recursion with a supply equals `recLS` at its step, by a generated proof | Q25, L16 (H1) | `IsRecGS`, `IsRecLS` (`Cleap/Bridge/PairRecRules.lean`); `IsRecLS.toRef` (`Cleap/Bridge/RecLSLift.lean`); `recToRefS`, `#logic_rec_supply` (`Cleap/Meta/PairTarget.lean`); L1 `addC.toRef_recS`, `addTwo.toRef_recS`, `addC_is_model`, `addTwo_is_model` (`Cleap/Bridge/V10Tests.lean`) |
| V10.1: V8's pairing at the actual lift, no model in the statement | Q25, D34, L15 (H1) | L2 `allocHaz_toRef`, `allocHaz_source`, `allocHaz_paired_actual` |
| V10.2: regions by suffix typed by a context fixed across fuels | Q25, L8 (H2, H3) | `Regions.Entry`, `regionCtx`, `regionCtx_covers`, `typed_every_fuel` (`Cleap/Bridge/Regions.lean`); L3 `allocT_region_typed`, `listCtx_misses`, `allocCtx_le_regionCtx` |
| V10.2: the overlap check, nested suffixes, delegation apart from a clash | D34, Q25 (H2, H4) | L4 `meet_iff`, `firstClash`, `firstClash_none`, `firstClash_some`, `firstClash_two_owners`, `check`, `layout_ok`; `delegated_ok`, `clashing_named`, `equal_suffix_refused`, `check_dup_owner`; M2 `m2_regions_ok`, M3 `m3_one_region` |
| V10.3: support over reachable alternatives beside `Supp` | L8, D34 (H5, H6) | L5 `SuppR`, `Supp.toR`, `TailFail`, `SuppR.toSupp`, `supp_iff_suppR` (`Cleap/Bridge/ReachSupp.lean`) |
| V10.3: each consumer selects in range | D38, Q25 (H6) | L6 `choose_lt`, `pval_agreeR`, `csel_agreeR`; `sel_moveR`, `SuppR.csel`; `pval_recLS_choice`, `SuppR.recLS_choice` |
| V10.4: a read set by term, fuel and supply; none under `Supp` | D34, Q25 (H7) | L7 `wT`, `wT_reg`, `suppR_wT`, `tailT_read_set` (`Cleap/Bridge/ReadSetTerm.lean`); L8 `tailT_no_read_set`, `tailT_no_W`; M4 `m4_tail` |
| V10.5: tests apart | Q25, L15 (H8) | M1 `m1_swap_fails`, `m1_swap_private_pairs`; M2 `m2_four_histories`; M3 `m3_shared`; M5 the pinned refusal of `twoHaz`; M6 the pinned refusals of `addZ` (H8) and `addD`, `m6_private_scrutinee`, `m6_hPR_refused` |
| No cost claim | L10 (H9) | None made |
| Axioms | L13 | M7 pins in `V10Tests.lean`: at most `[propext, Quot.sound]`; the audit re-pinned |

## 95. Step E5 (TASK-E5.md): what a generator records; instances on owned lifts; classification by purpose; the role table

Complete (E5.1 to E5.5 in PR 191; C2 for the lifter in follow-up E5.1b, which records `T.L.instLifted` and empties the known gaps); `doc/reports/REPORT-E5.md`. No statement changed; nothing renamed.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| E5.1: every generator entry point run in a controlled invocation; every added constant recorded, a lifted type, a skeleton (source), an auxiliary by a written clause, or a pinned known gap | D29 (J1–J3) | `Audit/Registration.lean` (`#registration_check`, `recordingTable`, the clauses, `knownUnrecorded`); `Cleap/Bridge/E5Registration.lean` (36 entry points, C1–C3); CR1 in `doc/CHECKS.md`; `scripts/test-checks.sh` §6 |
| E5.1: skeletons equal the plain definition | D29, L16 | `#registration_same_source` (`E5Registration`: `e5q`, `e5a`) |
| E5.2: every instance of a runtime class on an owned lift, with module and scope; outside the owner's set flagged unless local; union over separately loaded environments | D42, L16 (J4–J6) | `#logic_owner_scan` (`Cleap/Meta/Capability.lean`); `lake exe coverage` (`Audit/Coverage.lean`, `--owner-scan`); C4 `Cleap/Tests/E5RogueInstance.lean`, C5 `Cleap/Bridge/E5OwnerScan.lean`; CO2 |
| E5.3: category by purpose; dropped imports where unused; one module reusable | D32, L22 (J7) | `Cleap/Bridge/PairUnify.lean` (reusable bridge), `Axioms`, `B7BindingSearch` (import dropped, examples); reasons in `Audit/Inventory.lean` |
| E5.3: the library's uses of `Cleap.Source.Examples` in a source module of their own | D32, L15 (J8) | `Cleap/Source/Witnesses.lean`; `PairRouteClient` closure pin; C8 `E3Census`, `E3Isolation` |
| E5.4: view facts and the raw route's typing proof read by role name, version 1; unknown versions refused | D32, L22 (J10) | `viewFactFamilies`, `rawRouteFamily`, `familyAt`, `evidenceOf`; C9 `Cleap/Bridge/E5Roles.lean`; CF1 |
| E5.5: one audit job fits its budget; no split | D29 (J11, J12) | `Cleap/Bridge/AuditAll.lean` (34 s in CI after PR 188; heartbeat limit as budget) |

## 96. Step P11 (TASK-P11.md): the milestone: a generated query with a constrained pair result

P11.0 to P11.5 complete; P11.6 not met (stopped in the brief's order); `doc/reports/REPORT-P11.md`. No claim statement changed; nothing renamed.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| P11.0: the owner's projections of an unopened pair; the lifter maps `Prod.fst` / `snd` in an atom operand only (`LiftOwner.projections`); `OpsGoodS.hole` (and `OpsGoodS.good` removed); walks rewrite projection holes; G1 pins | M1, D41, L22, Q24 (G1) | `Cleap/Std/ProdProj.lean`; `Connect`, `Lift`, `KicsLean/AtomGuard.lean`; `Cleap/Bridge/P11Surface.lean` |
| P11.1: legality for pair programs: `Prod.L.LG`, `LegalShape`, the probe through non-refusal; generator legality for pair results | M2, L19 (G2) | `Cleap/Std/ProdLegal.lean`; `Cleap/Meta/Legal.lean`; `qa.legal` |
| The reader reads a projection atom operand (a local `let_ (fst …)`) and a pair `match` headed by an atom on a field (Fable's ruling 2b) | D41, L15 (G1, M5) | `Cleap/Bridge/Extract.lean`; `qa_reads`, `m6_reads`, `m7_reads`, `m8_reads` |
| P11.2: the query certified from generated goodness and typing; one valuation for the pair hole and its fields at every witnessed entry | M3, Q26, L17 (G3, I1) | `qa_certified`, `qa_witnessed`, `i1_round`, `i1_three_zero`, `i1_first` (`P11Query.lean`); `hole_fields` (`Cleap/Std/ProdProjSem.lean`) |
| P11.3: coverage of every observation from the joint source theorem, the generated evidence and schedule progress | M4, Q27, L17 (G4) | `Covered.of_sourceLevelA` (`Cleap/Bridge/CoverJoint.lean`); `qa_covered`, `qa_covers`, `qa_excludes`; the owner's `JointSem`, `LawfulJoint` (`ProdBranch`) |
| P11.4: the alias (diagonal), the second post (one canonical column), the contradiction (three statements; cut against exhaustive) | D10, D40, Q26 (G5, G6, G7, I4) | `P11Alias.lean`: `m6_covers_diag`, `m6_excludes`, `m7_columns`, `m7_witness`, `m8_empty`, `m8_sound`, `m8_none_witnessed`, `m8_rounds`, `i4_starved` |
| P11.4: two mutants measured against the query's term; the claims interface refuses them | Q27, D41 (I2, I3) | `i2_unsound`, `i3_covers_qa`, `i3_unsound` and the refusal pin (`P11Mutants.lean`) |
| P11.5: a fresh client; the audit's inventory; the record | D29, D42 (I5, I6, I7) | `P11Client.lean`; `Audit/Inventory.lean`, `Cleap/Bridge/AuditAll.lean`; `#logic_record qa` pinned |
| Gaps: the joint source theorems and characterisations by hand (`#logic_pair_source` refuses the query); keys and legality at a pair `match` site by hand; P11.6 | M1, M10 (G8) | REPORT-P11 F6 to F8 |

## 97. Design round after steps NEG2, S10, V9, V10, E5, P10 and P11 (19 December)

Follows `doc/REVIEW-NEG2-S10-V9-V10-E5-P10-P11.md`. Design text only; seven briefs. Sections 98 to 104 are reserved for B8, V11, P12, S11, G1, V12 and E6, in that order.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| The milestone's status: a proof of the design, not yet a facility; what certification, soundness and coverage each give on `qa` | D41, Q26, L17 | Review, first section; `CandCovers` read at `b87b655` |
| An answer is displayed as its residual with an example instance labelled apart | D41, L17 | Review; planned with the display |
| The claims command routes by capability, from a registered joint source theorem | D41, L15 | `doc/TASK-B8.md` |
| The joint source theorem generated: a free pair as one root with a realisation law; a guard with the joint meaning; guard and result readers | D34, D38, Q26 | `doc/TASK-V11.md` |
| A pair's post list is a superset of what the probe reaches; the key check over it can reject a term the search doesn't clash on | Q24, L19 | Run on Lean 4.25.0: `KeysOK` false, probe posts then fails; `doc/TASK-P12.md` N1 |
| The demand bound as one class; keys and legality at a matched pair from the owner's lemmas; typed narrowing | Q24, Q27, D42 | `doc/TASK-P12.md` |
| One preparation per visited post, with equality of the whole result | D36 | `doc/TASK-S11.md` |
| The public graph at a fixed public assignment, before closed results are used for negation or capsules | D43, D36 | Lean, no axioms: `closed_same`, `graph_differs`; `doc/TASK-G1.md` |
| A merge needs a typing context or a closed domain | D43 | Lean: the domain `x = y` isn't closed under merging |
| Reachable support as the general rule; the region check looks at parents | Q25, D38 | Evaluated: a ghost parent and a self-parent pass `Regions.check`; `doc/TASK-V12.md` |
| Gate coverage as expected against checked pairs; generated types recorded; the owner's capability contract | D29, D42, L13 | `doc/TASK-E6.md` |
| A table of rounds 0 to 4 isn't a statement about every round | D41, D40 | `gEq8_rounds` read: `List.range 5` |

## 100. Step P12 (TASK-P12.md): pairs where they are matched; the demand bound as one class

Report: `doc/reports/REPORT-P12.md`. Fable's ruling 1 (no escalation): option A, the pair hole carries its type code.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| P12.1: a pair's posts are a superset of what the probe reaches; the contract in the owner; agreement (every reached post is in the list), not the converse | Q24, L19 (N1, N2, R1, T1) | `Cleap/Std/ProdDemand.lean` (module doc, `Contract.t1`, `t1_root`, `t1_logged`); `probe_mem_kposts` (`Cleap/Std/ProdGen.lean`) |
| P12.2: `DemandBound.posts_mem` at every scope; closed form `posts_mem_nil`; the mixin `DemandBound.Scoped` and its module removed; every instance migrated | Q24, L17 (N3, R2) | `KicsLean/Derive.lean`; `Cleap/Std/ProdDemand.lean`; `Connect` |
| P12.3: key consistency at a matched pair from the owner's lemmas: narrowing an unopened pair, the opened pair's field inversions; the key walk accepts a pair scrutinee | Q27, D42 (N5, R3, R4) | `narrow_keys`, `mk_fst_keys_inv`, `mk_snd_keys_inv` (`ProdGen`); `Cleap/Meta/Keys.lean`; `m6.keyCons` |
| P12.4: legality at a matched pair, generated; the hole rule as a class for field types | Q27, D42, L19 (N5, R3, R4, T3) | `Prod.L.narrow_lg` (`ProdLegal`); `KicsLean/LegalHole.lean`; `Cleap/Meta/Legal.lean`, `Connect` (`instLegalHole`); `m6.legal`, `t3_dead`, `t3_control` |
| P12.5: typed narrowing: `narrow_lg` takes the scrutinee's type code, carried by `Prod.L.LG.hole`; no untyped form | Q24, Q27 (N7, R5) | `Prod.L.LG.hole`, `Prod.L.narrow_lg`, `typeCodeOf_fst`, `typeCodeOf_snd` |
| A shared key on both fields of a matched pair is not key-consistent; generated programs can't build it (one supply site per call) | L19, D36 (T2) | `t2_not_keyCons`, `t2Local_sites` (`Cleap/Bridge/P12Tests.lean`) |
| M6's coverage, diagonal and exclusion on the generated lemmas; hand lemmas removed | D41, Q26 (T4, acceptance 1) | `m6_covered`, R4 `example`s (`Cleap/Bridge/P11Alias.lean`) |

## 101. Step S11 (TASK-S11.md): one preparation per visited post

Complete (S11.1 to S11.4); `doc/reports/REPORT-S11.md`. No statement, pin or audit entry changed; the reference visit is gone.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| S11.1, S11.3: the visit prepares a post once and takes child and refusal from that one result; the round runs it | D36 | `bvisit` (`KicsLean/BranchSearch.lean`); `bbfs` unchanged in text |
| S11.2: W1, equality of the whole pair with the visit before step S11 (U2) | D36, L10 | `bvisit_eq` (proved first against `bvisitRef`, then with the reference unfolded); `S11Tests.t1_refused`, `t1_opens`, `t1_dead`, `t1_decided`, `t1_value` |
| W2: one round and the searches built from rounds, by rewriting | D36 | `bbfs_succ_cons`, `bbfs_succ_nil`; `searchB` and the staged runs over `bbfs` need no edit |
| W3: every theorem that mentioned `bvisit` keeps its statement; T2: the tables of rounds unchanged | D36, L10 | `bbfs_mono`, `bbfs_refused_reason`, `bbfs_covers`, `bbfs_answers_inv`, `bvisit_sim`, `searchB_root_iff` re-proved, statements unchanged; S9, S10 and P11 tables built with no edit |
| S11.4: the reference retired | D36 | `bvisitRef` removed |

## 102. Step G1 (TASK-G1.md): the public graph of a query

Complete (G1.1 to G1.5); `doc/reports/REPORT-G1.md`. New modules only; no statement of `KicsLean/Negation.lean` or `KicsLean/NegProjection.lean` changed. The graph is stated on valuations through NEG2's interface and defined from the source reading of the public root; coverage is proved on the domain of valuations canonical on public subtrees (REPORT-G1 F1).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| G1.1 (X1, X2): a query with polarity, public roots and a graph indexed by a public valuation and an observed value | D43 | `KicsLean.Graph.Query`, `Query.graph_agree` (`KicsLean/Graph.lean`) |
| X3: graph soundness and graph coverage, two statements over a representation shared by every reader | D43, D41 | `GraphSound`, `GraphCovers`, `graphSound_of_self`, `.mono` |
| Y2 (X5): the closed relation from the graph; not the converse | D43, Q26 | `closed`, `GraphSound.closed`, `GraphCovers.closed`, `closed_not_determines`; `closed_iff_obs`, `sourceSound_of_graphSound`, `covered_of_graphCovers` (`Cleap/Bridge/Graph.lean`) |
| Y3 (X4): the source graph reads the public root only | D43 | `srcGraph_invariant`; T2 `succFree_private` (`Cleap/Bridge/G1Query.lean`) |
| X6: merging only under a closure proof; the coverage domain is closed | D43 | `ClosedUnderGlue`, `glue_mem`, `closedUnderGlue_admissible`, `ClosedUnderGlue.inter`, `CanonOn`, `Dom`, `closedUnderGlue_dom`; T3 `not_closed`, pinned failure (`Cleap/Bridge/G1Scratch.lean`) |
| Y1 (G1.3): the graph theorem for the search, from the pairing at the public environment | D34, D41, L15 | `graphSound_of_sndAt`, `graphCovers_of_cmpAt`, `CandRep`, `LateRep` |
| Y1, generated: `#logic_graph q` | L13, L22 | `Cleap/Bridge/GraphGen.lean`; `dblFree.graphSound`, `dblFree.graphCovers`, `succFree.*`; refusals pinned; registration fixture in `Cleap/Bridge/E5Registration.lean` |
| G1.5 (X7, X8): results with a stage, a joint model and an explicit gap; gapped results are never evidence | D36, D41, D43 | `Gap`, `Result`, `answersAt`, `rel_false_of_noNeg`, `rel_of_gapped`; T4 `succFree_cut_empty`, `succFree_cut_noEvidence`, `succFree_noNeg` |
| Y4 (X9): evidence at the public domain with positive part the graph; answers sound against the graph; coverage against the graph | D43, D24 | `graphEvidence`, `graphEvidence_sound`, `ResultsSound`, `projectGraph`, `projectGraph_sound`, `PosCovers`; `candResults`, `resultsSound_of_graphSound`, `posCovers_of_graphCovers`; `succFree_resultsSound`, `succFree_posCovers` |
| T1, Y5: the free bit and its complement: closed claims equal, graphs differ, each graph theorem refuses the other program | D43, Q26 | `closed_same`, `closed_claims_equal`, `closed_accepts_mutant`, `graph_differs`, `idB_refuses`, `notB_refuses`, `idB_refused`, `notB_refused`, `idB_graphSound`, `notB_graphSound`, `idB_resultsSound` (`Cleap/Bridge/G1Mutant.lean`) |
| Criterion 3: the new generated names audited | L13 | `Cleap.Bridge.AuditAll` imports `G1Query`, `G1Mutant`; global pin re-pinned; `lake exe coverage` |

## 103. Step V12 (TASK-V12.md): reachable support as the general rule; a region check that looks at parents

V12.1 to V12.5 complete; `doc/reports/REPORT-V12.md`. No statement of step V10 or V8 weakened: `iterS_cmp` and `CmpF.recNatS` derived with their statements unchanged; `typed_every_fuel` strengthened, its V10 form kept as `typed_every_fuel_isSome`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| V12.1: the check looks at parents: an owner of the table, not itself, no cycle, a strictly containing region | Q25, D34 (Z1, A1) | `parentFaultOf`, `parentFault`, `ParentsOK`, `check`, `check_ok` (`Cleap/Bridge/Regions.lean`); T1 `t1Tables`, `t1_refused` (`Cleap/Bridge/V10Tests.lean`) |
| V12.1: delegation is a call: a generated table's edges come from the call sites | Q25 (Z2) | `CallSites`, `layoutOf`, `layoutOfAux_eq_layout`, `callEdges`, `tableEdges`, `edgeCheck`, `edgeCheck_ok`; walker `callSitesOf`; T2 `t2_layout`; T3 `t3Removed`, `t3NonCaller`, `t3_refused` |
| V12.2: reachable environments and their agreement | D38 (Z3, Z4, A2) | `SuppNotion` (`full`, `reach`), `SuppEnvG`, `SuppEnvR`, `suppEnvG_full`, `SuppEnv.toR`, `envOf_agreeR`, `envOf_agreeG`; `CmpG`, `CmpFG`, `CmpR`, `CmpFR`, `cmpG_full`, `cmpFG_full`, `CmpR.toCmp`, `CmpFR.toF`; `CmpG.var`, `.nzero`, `.succ`, `.choice` (`Cleap/Bridge/ReachSupp.lean`); `a2_tailT` |
| V12.3: the step consumer on reachable support | D38, Q25 (A3) | `stepS_cmpG` (`Cleap/Bridge/AllocRec.lean`) |
| V12.4: the recursion rule on reachable support, V8's derived | D38, Q25 (A4, T5) | `iterS_cmpG`, `CmpFG.recNatS`, `CmpFR.recNatS`; `iterS_cmp`, `CmpF.recNatS` derived; `addCxx_cmpFR`, `t5_tailT_reach`, `t5_full_refused`, `t5_tailF_reach`, `t5_tailF_full`, `t5_tailF_agree` (`Cleap/Bridge/ReadSetTerm.lean`); `t5_separating`, `t5_tail_fails` |
| V12.5: one syntactic recursive call, refused by name otherwise | Q25 (Z5, T4) | `recCallSupplies`, `recToRefS`'s doc comment and refusal (`Cleap/Meta/PairTarget.lean`); M6's pin for `addD` |
| V12.5: sort and owner of each allocated site | Q25, L8 (Z6, A5) | `innermost_spec`, `typed_every_fuel`, `typed_every_fuel_isSome`; `a5_allocT_owner` |
| Axioms | L13 | Pins in `V10Tests.lean`: at most `[propext, Quot.sound]` |

## 104. Step E6 (TASK-E6.md): what the gate actually checked; generated types; the owner's capability contract

Complete; `doc/reports/REPORT-E6.md`. No statement changed; nothing renamed; no pin of generated code moved.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| E6.1: coverage as expected against checked pairs of audit kind and declaration name, both differences printed, counts per kind | D29 (Q1) | `AuditKind`, `auditRunExt` (`Cleap/Meta/Ext.lean`); `coverageDiff` (`Audit/Inventory.lean`, tests in `Audit/InventoryTests.lean`); `Audit/Coverage.lean`; CI2 |
| E6.1: a job's own record only; importing isn't checking | D29 (Q2) | `checkedBy` (`Audit/Coverage.lean`); T2 fixtures `Cleap/Tests/E6GateFixture.lean`, `E6GateJob.lean`, `E6GateJobGated.lean`; `scripts/test-checks.sh` §7 |
| E6.1: the gate audit as a job; bypasses over the main environment pinned by a gate job | D29, D33 | `Cleap/Bridge/AuditGates.lean`; `bypassesOf`, `auditBypassExt` (the bypasses each run reported, a snapshot) and step 5 of `Audit/Coverage.lean`; T1 and fixture `Cleap.Tests.E6GateJobLate` in `scripts/test-checks.sh` §7 |
| E6.1: only the audit's modules write the record | D29 | `auditRunModules`, `auditRunViolations` (`Audit/Inventory.lean`), run by `lake exe inventory`; scratch test in `scripts/test-checks.sh` §4 |
| E6.2: generated inductive types recorded and audited: group, constructors, recursors, auxiliaries by E5's rule, safety, axioms | D29, L13 (Q3) | `generatedTypeExt`; `recordGeneratedTypes` in `Cleap/Meta/Types.lean`, `Cleap/Meta/Connect.lean`; `#audit_types` (`Audit/Types.lean`), pinned in `Cleap/Bridge/AuditAll.lean`; CT1 |
| E6.2: the registration rule's types' clause compared with the record | D29 | `typesUnrecorded` (`Audit/Registration.lean`); T3 in `scripts/test-checks.sh` §7 |
| E6.1: a scoped result keyed by the scope's hash, never reused under another scope | D29 (Q4) | `scopeKey`, `ScopeMemo` (`Cleap/Meta/Audit.lean`, `#guard`s); T4 in `Cleap/Bridge/E6Tests.lean` |
| E6.3: per owned lift a contract of capabilities, operations and hypotheses on fields; a capability with no instance and an instance with no row fail | D42 (Q5–Q7) | `Cleap/Std/Contract.lean` (product: 12 rows; bits: 13); `Audit/Contract.lean` (C1–C6, `#owner_contract`, `#owner_contract_reference`); T5 in `Cleap/Bridge/E6Tests.lean`; CK1 |

## 105. Design round after steps S11, V12, G1, P12 and E6 (19 December)

Follows `doc/REVIEW-S11-V12-G1-P12-E6.md`. Design text only; two briefs amended (B8, V11; sections 98 and 99 stay reserved for them) and six new ones. Sections 106 to 111 are reserved for G2, NEG3, S12, V13, P13 and E7, in that order.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| The public graph is the primary specification of an open query; the user's theorem is over decoded values, with whole-subtree agreement kept internal | D43, D41, L17 | Review, G1 item 1; `doc/TASK-G2.md` A1 to A3 |
| Public binders named; an unused public variable is an unconstrained input | D43, L15 | `doc/TASK-G2.md` A4, A5 |
| Graph formation, soundness and coverage as three requests; closed claims derived from open ones; the derivation shown by dependencies, not by `rfl` | D41 | `doc/TASK-G2.md` A6 to A8; `doc/TASK-B8.md` H5 |
| A cut is an event of a run or branch, not a result | D43, D36 | `Result.value` read at `5b82050`; `doc/TASK-G2.md` A11 |
| Negative coverage as three implications; the strong claim only where refutation completeness is proved | D43 | Lean, no axioms: the open predicate with everything false meets the first three and not `¬G → R⁻`; `doc/TASK-NEG3.md` D3, D4 |
| The observation domain fixed before complementing | D43 | Lean, no axioms: `¬ Total v → ¬ srcGraph body p ρ v`; `doc/TASK-NEG3.md` D1 |
| Refuting one result isn't refuting existence | D43 | Lean: the successor graph at 2; `doc/TASK-NEG3.md` D6 |
| Validity of one residual apart from coverage of the family | D43, D36 | Lean, no axioms: an all-gapped family satisfies `ResultsSound`; `doc/TASK-NEG3.md` D9 |
| One prepared value in the pruned visit, with a shared decision | D36 | `pvisit` read; `doc/TASK-S12.md` |
| Completeness rules stated over a support notion | D38, Q25 | REPORT-V12 F1 |
| A region table's three claims; exact roots; a sharing identity; call summaries | Q25 | Evaluated: a parentless owner at `[2]` passes `check` and `edgeCheck`; `doc/TASK-V13.md` |
| Key consistency by its sufficient condition; the lifter invariant unclaimed | Q24, L19 | `doc/TASK-P13.md` K1 to K4 |
| `LegalHole` stays a separate class | Q24, D42 | Review, P12 item 2 |
| Expected, examined, verdict met; bypasses in a fixture; one typing-shape instance; two providers; uniform groups | D29, D42, L13 | Both `instTypedShape` declarations and `groupOf` read; `doc/TASK-E7.md` |
| B8: the expected proposition reconstructed; an instance mismatch tested. V11: compositional realisation; K6's queries named correctly (`m7` is satisfiable, `m8` the contradiction) | Q26, D34 | `P11Alias.lean` read; the two briefs' amendments |

## 98. Step B8 (TASK-B8.md): the claims command consumes a registered joint source theorem

Complete (B8.0 to B8.4); `doc/reports/REPORT-B8.md`. No claim statement changed; nothing renamed.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| B8.1: the claims command reads the active `source` registration and, for a joint theorem, derives soundness and coverage from it (`SourceSound.of_sourceLevelA`, `Covered.of_sourceLevelA`); no theorem name assumed; scalar routes kept | D41, Q26 (C1, C3, C4) | `jointSource?` and the joint route of `#logic_derive_claims` (`Cleap/Meta/PairGen.lean`) |
| The fixed statement rebuilt and compared by definitional equality, at registration and at use; a refusal names every component that differs | D41 (C2, T4, T5) | `sourceLevelADiff`, `sourceDiffLine` (`Cleap/Meta/Capability.lean`); `Cleap/Bridge/B8Refusals.lean`, `B8Bypass.lean`, `B8Diamond.lean` |
| A fresh client registers only the hand joint source theorem; the emitted claims have P11's statements and don't use its hand claims; a second schedule; a schedule without leaf progress | D41, L19, L22 (H2 to H5, T1 to T3) | `Cleap/Bridge/B8Client.lean` |
| Coverage's record says what it gives: a witnessed label and a representing valuation, not a displayed model | D41 (C7) | `Capability.lean` (record and summary); the command's coverage line |
| The route's emissions recorded (E5's registration check) | D29, D32 (B8.4) | `#registration_check` in `B8Client.lean` |

## 106. Step G2 (TASK-G2.md): the public claim as the one the user reads

Complete (G2.1 to G2.5); `doc/reports/REPORT-G2.md`. No statement of `KicsLean/Negation.lean`, `KicsLean/NegProjection.lean` or G1's part of `KicsLean/Graph.lean` changed. The pairing of a query with a graph runs once, at the public environment, on the open term of the named public binder; the closed halves follow by the `let` rule.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| G2.1 (A2, B1): the user's theorem over the input numeral and the observed value, both directions, `LateRep` kept | D43, D41 | `numGraph`, `soundAt_of_graphSound`, `coversAt_of_graphCovers`, `canonAt` (`Cleap/Bridge/Graph.lean`); generated `q.soundAt`, `q.coversAt`; `succFree_two_three`, `succFree_only_succ` (`Cleap/Bridge/G2Query.lean`) |
| A3, T1: IDs past the root's arity are not part of the question | D43 | `srcGraph_root`; `t1_same_answers` |
| G2.2 (A4, B2): the public binder named; the open term checked by the kernel; reordering and renaming private unknowns change no graph | D43, L15 | `OpenAt`, `OpenAt.derives_iff`, `swapRen`, `derives_swap_iff`, `open_public_swap_iff`, `srcGraph_congr`; `#logic_graph q public x`, `q.opened`; T2 `t2_same_graph`, `succFreeRn.body = succFree.body`, `t2_other_binder_differs` |
| A5, T3: an unread public binder is an unconstrained input | D43 | `constQ.*`, `t3_constant`, `t3_covers` |
| G2.3 (A6, T4): graph, soundness and coverage as three requests; coverage alone needs the schedule's facts | D41, L13 | `#logic_graph`, `#logic_graph_sound`, `#logic_graph_covers` (`Cleap/Bridge/GraphGen.lean`); T4 refusal pinned; refusals in `G1Query.lean`; fixtures in `Cleap/Bridge/E5Registration.lean` |
| G2.4 (A7, A9, B3): the closed halves from the open ones; the realisation premise named and discharged for numbers | D41, D34 | `snd_of_open`, `cmpF_of_open`, `Realizes`, `realizes_nat`, `closed_iff_obs_open`, `sourceSound_of_graphSound_open`, `covered_of_graphCovers_open` |
| A8: which derivation, by dependencies | D41 | `directDeps` checks of `dblFree.snd`, `.cmpF`, `.sound`, `.covered`; recorded origins (`G2Query.lean` §B3) |
| A10: what positive coverage drops | D43 | doc comment of `posCovers_of_graphCovers` |
| G2.5 (A11, B4): a cut is an event beside the results; a cut round establishes no absence | D36, D43 | `CutCause`, `CutEvent`, `RoundReport`, `RoundReport.noNeg` (`KicsLean/Graph.lean`); `roundCuts`, `roundReport`, `fuel_mem_roundCuts`, `budget_mem_roundCuts`, `not_exhaustive_of_cut`, `roundReport_witness`; T5 `t5`, T6 `t6`, T7 `t7_fuel`, `t7_budget` |
| Criterion 3: the new generated names audited | L13 | `Cleap.Bridge.AuditAll` imports `G2Query`; global pin re-pinned; `lake exe coverage` |

## 107. Step NEG3 (TASK-NEG3.md): what a complement is

Complete (NEG3.1 to NEG3.6); `doc/reports/REPORT-NEG3.md`. No statement of NEG1, NEG2, G1 or G2 changed; `KicsLean/Graph.lean` was not edited. Nothing is generated: the registry records theorem names only.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| NEG3.1 (D1, T2): an observation domain in the specification; claims of either sign quantify over it; a run's full results carry their value's proof | D43 | `Spec.obs`, `Run.obs_full`, `Run.obs_of_rel` (`KicsLean/Complement.lean`); `t2_partial` (`Cleap/Bridge/NEG3Complement.lean`) |
| NEG3.2 (D2, T6): one specification holds interface, graph, observations and declared negative evidence with E⁻ → ¬G; runs indexed by it | D43, L15 | `Spec`, `Spec.query`, `Spec.evidence`, `Run S s`; T6 pinned type error, `(sf.query true).graph = (sf.query false).graph` |
| D5: `graphEvidence` is the evidence of the specification whose rules are complete | D43 | `Spec.ofComplete`, `evidence_ofComplete` (`rfl`), `refComplete_ofComplete` |
| D6 (T3): "no result at ρ" is another specification; a negative answer about `(ρ, v)` refutes no existence | D43 | `Spec.noResult`; `t3_sound`, `t3_hiding_refused`, `t3_not_absence`, pinned type error |
| NEG3.3 (D3, D4, E1): three claims, three registrations; the strong claim a theorem | D43, D41 | `NegSound`, `NegCoversRules`, `RefComplete`, `RefutesAll`, `refutesAll_of`, `refComplete_of_refutesAll`, `IsComplement`; `@[logic_neg_claim]`, `#logic_neg_claims` (`Cleap/Meta/NegClaim.lean`) |
| D7 (T4): a complement of a union excludes every branch; a complement of one branch is refused | D43 | `NegSound.excl_branch`; `low_as_band` refusal pinned, `lowAsBand_not_sound` |
| NEG3.4 (E2, T1): the open predicate | D43, L24 | `openSpec`, `open_predicate`, `open_no_strong`; listing pinned (strong claim not derived) |
| NEG3.5 (E3, E4): a linear atom over one public number root, complemented by a checked procedure; exact split apart from an incomplete procedure | D43, L13 | `Lin.compl`, `Lin.compl_some`, `atomSpec`, `negRun_complement`, `atom_exactSplit`, `ExactSplit`, `probeRun_sound`, `probeRun_not_exact`, `probeRun_not_covers` |
| NEG3.6 (D9, E5, T5): validity of one residual against coverage of the family | D43, D41 | `Valid`, `Display`, `Display.rel_answers`, `Display.resultsSound`; `valid_iff`, `t5`, `t5_bogus`, `t5_answer`, `t5_open`, `t5_no_coverage` |
| D10 (T7): a cut beside a witness establishes no absence | D36, D43 | `Run.ofReport`; `t7_cut` |
| Criterion 1: no classical axiom in E1–E5 | L13 | `#print axioms` pins (at most `propext`, `Quot.sound`) |

## 108. Step S12 (TASK-S12.md): one decision in the pruned visit

Complete (S12.1 to S12.4); `doc/reports/REPORT-S12.md`. No statement, pin or audit entry changed; the reference definition is gone. The counters take their children from the visit's own decision, so F4 lists no path as still computing twice.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| S12.1, F1, F2: one decision of a node (children, keyed refusal), shared by both visits; no credit in it | D36 | `bdecide`, `bdecide_eq`, `bnote`, `brecord_eq_bnote` (`KicsLean/BranchSearch.lean`); `bvisit` on it, `bvisit_eq` unchanged in statement |
| S12.2, H1, F3: the pruned visit on the decision, equal to the old definition in its whole output | D36, L10 | `pvisitWith`, `pnote`, `precord_eq_pnote`, `pvisit_eq` (`KicsLean/BranchPrune.lean`; proved first against `pvisitRef`); `S12Tests.t1_pruned`, `t1_kept`, `t2_refused`, `t3_zero`, `t3_zero_refutable` |
| H2: every theorem that mentioned `pvisit` or `precord` keeps its statement; T4: tables and counter pins unchanged | D36, L10 | Proofs re-routed through `pvisit_eq` in `BranchPrune`, `BranchPar`, `BranchRounds`, `BranchDelivery`, `Counters`, `DeliveryPolicy`, `Prediction`, `LocalDiscovery`, `K7Rounds`; no statement or pin moved |
| S12.3, F4, H3: the counters on the same decision | D36, L10 | `pvisitI`, `pvisitI_eq` (`KicsLean/Counters.lean`); `pvisitC`, `pvisitC_eq` (`KicsLean/BranchDelivery.lean`); `S12Tests.h3_counters` |
| S12.4: the reference retired | D36 | `pvisitRef`, `pvisit_eq_ref` removed |

## 109. Step V13 (TASK-V13.md): region tables: exact roots, a sharing identity, call summaries

V13.1 to V13.5 complete; `doc/reports/REPORT-V13.md`. No statement of step V10 or V12 weakened (T6); Z5 stays. The roots are checked by a new `exactCheck` beside V12's `edgeCheck` (REPORT-V13 F6).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| V13.1: a generated table is exact; a hand table declares its extra roots | Q25 (G2, I1, T1) | `rootsOf`, `genRoots`, `rootCheck`, `rootCheck_ok`, `exactCheck`, `exactCheck_ok`, `rootsOf_layoutOfAux`, `layoutOf_exact` (`Cleap/Bridge/Regions.lean`); `v13_extraRoot_gap`, `v13_t1`, `v13_layout_roots` (`Cleap/Bridge/V10Tests.lean`) |
| V13.2: a sharing identity fixed before inlining; two identities never share a supply | Q25 (G3, G4, I2, T2, T3) | `Use`, `Summary`, `pairFault`, `identCheck`, `identCheck_disj`, `identCheck_shared`, `disj_paths`; walker `summaryOf` on `G.eq_def`, `callSitesOf` derived; `sharedRecSupply` in `recToRefS` (`Cleap/Meta/PairTarget.lean`); mutant `mutTwo`, `v13_t2`, `v13_t3`, `v13_addTwo_disj` |
| V13.3: delegation against local allocation; V12's call sites derived | Q25 (G5, T4) | `Callee`, `UseKind`, `Summary.callSites`, `conform`; `v13_t4` |
| V13.4: the summary proved from the model for one recursive call | Q25, D38 (G6, I3) | `Mentions`, `StepLocal`, `recLS_summary`, `recLS_covers`, `Covers`; `stC_local`, `addC_summary` |
| V13.5: a higher-order callee's summary supplied and checked at instantiation; an unknown callee refused by name | Q25 (G7, I4, T5) | `SumEnv`, `instUse`, `instantiate`, `instantiate_identCheck`, `flatTable`, `instantiate_exact`; `hoLevel`, `v13_t5`, `namedSum`, `v13_i4` |
| The sort a site needs: a named goal per instance | Q25, L8 (G8) | `Fits`, `SortGoal`; `allocHaz_sortGoal` |
| Axioms | L13 | Pins in `V10Tests.lean`: at most `[propext, Quot.sound]` |

## 110. Step P13 (TASK-P13.md): key consistency by its sufficient condition; a shared guard

Report: `doc/reports/REPORT-P13.md`. Fable's ruling 1 (no escalation): a guarded value passed into a call is recorded and pinned, not fixed here.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| P13.1: at a fixed valuation a pair is key-consistent iff each field is and common keys carry one atom | Q24, L19 (K1, L1) | `keyCons_mk_iff`, `keyCons_mk`, `PostsAgree` (`Cleap/Std/ProdDemand.lean`); `mk_keys_agree` (`Cleap/Std/ProdGen.lean`) |
| P13.1: independent calls under distinct sites share no key | Q24, L19 (K2, L2, T2) | `noCommonKey_sites`; `t2_sites` (`Cleap/Bridge/P12Tests.lean`) |
| P13.1: one guarded value in both fields; the key walk's rule for identical fields | Q24, L19 (K3, L3, T1) | `mk_keys_self`, `keyCons_mk_self`; `Cleap/Meta/Keys.lean`; `l3.keyCons`, `t1_shared` |
| The lifter invariant ("never rejected") unclaimed; a guarded value passed into a call has no generated keys (pinned) | L19 (K4) | owner module doc; REPORT-P13 F1, F2; the `run_cmd` pin in `P12Tests` |
| P13.2: premises of the scoped demand law recorded | Q24 (K5) | doc comments of `posts_mem` (`ProdDemand`) and `probe_mem_kposts` (`ProdGen`) |
| P13.3: a literal continuation closes in `cleap_legal`; a constant one is not unfolded | L19 (K7, T4) | `t4_tactic`, `t4_hand`, the `k3c` pin |
| P12's raw term still refused | L19 (T3) | `t2_not_keyCons`, `t3_disagree` |

## 111. Step E7 (TASK-E7.md): fixtures, one instance, two providers, uniform groups

Complete; `doc/reports/REPORT-E7.md`. No statement changed; nothing renamed; no pin of generated code moved.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| E7.1: one `TypedShape (Prod.L α β)` instance, `ProdInst`'s; synthesis in three import shapes | D42 (M1) | `Cleap/Std/ProdGen.lean` (removed); T1 in `Cleap/Tests/E7ShapeInst.lean`, `E7ShapeGen.lean`, `E7Shape.lean` |
| E7.2: the gate audit's deliberate bypasses in a fixture; the ordinary jobs allow none | D29, D33 (M2) | `Cleap/Tests/E7GateBypass.lean` (fixture; its audit pinned); `Cleap/Bridge/AuditGates.lean` (pin `[]`); step 5 of `Audit/Coverage.lean`; T2 in `scripts/test-checks.sh` §8; CI2 |
| E7.3: two providers for an overlapping head in one contract row fail unless declared a specialisation; stale declarations fail | D42 (M3) | `Specialisation` (`Cleap/Std/Contract.lean`); C7, C8, `headsOverlap` (`Audit/Contract.lean`); T3 `#guard`s there; CK1 |
| E7.4: a mutual group has one classification | L13 (M4) | `uniformClass`, `groupOf` (`Audit/Types.lean`); T4 `#guard`s and the kernel's refusal pinned there; CT1 |
| E7.4: proof profile for proofs and predicate families of a predicate group; the rest counted and pinned | L13 (M5) | `proofLike`, `pinnedData` (`Audit/Types.lean`), pinned in `Cleap/Bridge/AuditAll.lean`; fixture `Audit.Types.E7Large` |
| E7.5: the record of selected instances retired | D42 (M6) | `Cleap/Meta/Capability.lean` (Y7's check keeps no record); T5 in `Cleap/Tests/E7Shape.lean` |
| E7.6: the scope memo's guarantee is a fresh memo per run, not the hash | D29 (M7) | comments on `scopeKey`, `ScopeMemo`, `structuralViolationsM` (`Cleap/Meta/Audit.lean`) |
| E7.6: expected, examined and verdict met per kind; gates marked as resting on the pin | D29 (M8) | `countsLine` (`Audit/Coverage.lean`, `#guard`); CI2 |

## 99. Step V11 (TASK-V11.md): the joint source theorem, generated; the milestone closed

Report: `doc/reports/REPORT-V11.md`. Fable's ruling 1 (no escalation). P11.6 closed.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| A free pair is one root: `HoleScalar (Prod.L α β)`, totality `gr_onto`, `decode_gr` | D34, J1 | `instHolePair` (`Cleap/Bridge/PairEnvKit.lean`) |
| The realisation law, compositional | D38, J1 (K1) | `hole_real`, `hole_real_typed`, `prod_shape`, `children_eq` (`Cleap/Std/ProdProjSem.lean`); `nested_real` (`V11Tests`) |
| Key and truth apart; the atom guard as a reader | D34, J2, J3 (K2) | `q.guard_shape` (emitted), `guard_atom_value`, `truth_congr`, `GSA`, `GCA`, `FS.proj`, `FC.proj` (`Cleap/Bridge/PairEnvAtom.lean`) |
| The meaning-free rule with guard and result readers; V9's rule derived | D34, J4, J5 (K3) | `env_core`, `SourceLevelA.env_rule2`, `Completes.of_keep`, `Completes.and` (`Cleap/Bridge/PairEnvJoint.lean`); `SourceLevel.env_guard_rule` (`PairEnvGuard.lean`) |
| The emitter's joint route | Q26 (K4) | `emitJoint` (`Cleap/Meta/PairEnvEmit.lean`); `type_of% @qa.sourceA = type_of% @qa_sourceA` (`B8Client`) |
| The milestone's fresh client: query, emitter, claims command | Q26 (K5) | `Cleap/Bridge/B8Client.lean` |
| Mutants, the root read twice, demand kept, alias refusals | J1, J7 (T1–T5, K6) | `Cleap/Bridge/V11Tests.lean` |

## 112. Design round after steps B8, V11, G2, NEG3, P13, S12 and E7, with V13 in review (19 December)

Follows `doc/REVIEW-B8-V11-G2-NEG3-P13-S12-E7-V13.md`. Design text only; seven briefs. Section 109 stays reserved for V13 (pull request 207). Sections 113 to 119 are reserved for G3, NEG4, G4, V14, V15, P14 and E8, in that order.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| The product milestone closed for its fragment; the next is a public product with both requests | D41, Q26, L17 | Review, judgement and last section; `doc/TASK-G4.md` |
| Graph validity apart from evidence validity; "certified" names its object | D43 | Lean 4.25.0, no axioms: on the open specification a graph-valid display whose run isn't `NegSound`; `doc/TASK-NEG4.md` N1 to N4 |
| Run-specific claims carry their run; the strong implication only for one run | D43 | `doc/TASK-NEG4.md` N5 |
| An exact decision is the split with both soundnesses, in `Prop`; no decider claimed | D43 | `doc/TASK-NEG4.md` N6 |
| Absence as a request; a semantic obligation, licensed by a rule; no snapshot required | D43 | `doc/TASK-NEG4.md` N7 to N9 |
| The bounds procedure reaches runtime atoms through a meaning-preservation lemma | D43, D9 | `doc/TASK-NEG4.md` N10 |
| The selection of public binders as data; a named environment; proved permutations | D43, L15 | `doc/TASK-G3.md` S1 to S7 |
| The environment rule is one theorem; public agreement for a graph | D34, D38 | REPORT-V11 F3, F6; `doc/TASK-G4.md` M1 |
| Atoms of several terms by induction on operands; demand kept under cancellation; a permanent independent-pair mutant; a first page | D34, Q26 | `doc/TASK-V14.md` |
| A registration's statement rebuilt at use; diagnostics from the theorem's type; transport across encodings | D41, D32 | REPORT-B8 F2; `doc/TASK-E8.md` H6, H7 |
| A failed generator leaves nothing; the claims command in three phases | D29, D41 | REPORT-E7 F2; `doc/TASK-E8.md` H1 to H4 |
| Exceptions to the two-provider check carry a minimal client and a combined test | D42 | `doc/TASK-E8.md` H8 |
| One decision for both visits and both counters | D36 | REPORT-S12 |
| Keys for a guarded value passed into a call, by a rule at the binding | Q24, L19 | REPORT-P13 F1; `doc/TASK-P14.md` |
| An instantiated summary is checked as a table; a callee at its delegated root is a use on that owner | Q25 | Run on `3064c76`: instantiation, identity and root checks pass, `check` fails; `doc/TASK-V15.md` |

## 113. Step G3 (TASK-G3.md): which binders are public, as data; several named inputs

Follows `doc/TASK-G3.md`; report `doc/reports/REPORT-G3.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| The selection as data (`Sel`: gaps and types); `OpenAt` and `Fixed` indexed by it; the open term a function of it | S1, A1 | `Graph.OpenAt`, `Fixed`, `OpenAt.fixed_iff`, `OpenAt.unique`; G2's one-input theorems derived (`snd_of_open`, `cmpF_of_open`) |
| No index recovered from a proof; the requests read `q.pubs` | S2, T3 | `GraphGen.readPubs`; `G3Query` §T3 (opening by a helper theorem accepted) |
| Per binder: name, position, root printed; names checked against the skeleton by every request; the elaborator's part stated | S3, S4, T2 | `#logic_graph` report; `GraphGen.setup`; `G3Query.t2_kernel`, the refused mutant `relM` |
| Several number inputs: graph, soundness, coverage over a named environment in source order; late rounds and stopping runs kept | S5, A2, T1 | `NumSel`, `selGraph`, `graphSound_of_sndAtN`, `graphCovers_of_cmpAtN`, `soundAtN`, `coversAtN`; `G3Query` §T1 |
| Private reordering keeps the graph; public reordering is a proved permutation | S6, S7, A3, T4 | `Fixed.exch_iff`, `Fixed.pub_congr`, `Fixed.priv_congr`; `G3Query.s6_same_graph`, `t4_perm`, `t4_differ` |
| The unread input's root from allocation; the 64-path bound removed | S8, A4 | `GraphGen.allocRoot`; `G2Query` constQ; `G3Query.const2`, `t5_indep` |
| Coverage with no solver premise for an atom-free program | S9, A5, T5 | `graphCovers_of_cmpAtN_run`, `graphCovers_of_cmpAtN_noAtom`; `G3Query` §T5 with the negative control |
| Unsupported openings stay closed-only | S10 | `GraphGen.openSel` refusal |
| Registration fixtures for the changed commands | Criterion 2 | `E5Registration` (`e5g`, `e5g2`) |

## 115. Step G4 (TASK-G4.md): the milestone, a public pair with a positive and a negative request

Follows `doc/TASK-G4.md`; report `doc/reports/REPORT-G4.md`. G4.0 to G4.5 complete; G4.6 (optional) not done.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| What refuses, pinned | G4.0, T1 | `G4Query` §T1 (`mixed`, `qaM` through `#logic_pair_source`, a request before the graph) |
| Public agreement per reader; the environment rule at one valuation; the present conclusion derived | M1, C1 | `PairEnvJoint.Keeps`, `Keeps.of`, `env_at`, `env_core_keep` |
| One public pair input: selection, environment query, domain premise for every total pair | M2, G4.1 | `Graph.selGraph` (any result type); `GraphPair.envQuery`, `EnvReads`, `envReads_real`, `realise_canon`, `dom_of_total`, `pairAt` |
| Positive graph: soundness and coverage at `(k, j)`, generated | M3, C2, G4.2 | `graphSound_of_readers`, `graphCovers_of_readers`, `soundAt_env`, `coversAt_env`; `GraphGenPair.runGraphPair`, `runSoundPair`, `runCoversPair`, `elabLogicGraphPair` (a second elaborator per command); `PairEnvEmit.jointParts`; `G4Tutorial`; readable: `G4Query.qa.graph_iff`, `sound_readable`, `covers_readable` |
| Closed claims by hiding the input, V11's statements, not from `qa.sourceA` | M4, C3 | `sourceSound_of_graphSound_real`, `covered_of_graphCovers_real`; `G4Query` §M4 (`type_of%` by `rfl`; `reaches`) |
| The independent-pair mutant: closed claims accept it, the public theorem refuses it at a computed round | M5, C4, T3 | `G4Query.qaM.sourceA_qa`, `qaM.closed_sound`, `qaM.closed_covered`, `qaM_candRep`, `qaM_refused` |
| An excluded output that satisfies the guard | M6, C5 | `G4Query.c5` |
| Absence at a failed guard on a projection, by a named rule | M7, C6 | `NEG4Absence.AbsRule.guardProjAtom`, `guardProj_excl`, `AbsName`, `absRule?`, `absRule?_sound`; `NegReply.absSpecE`, `absRunE`, `absent_of_rule`; `G4Query.c6`, `c6_request` |
| An open rule set: sound, covers its rules, not refutation complete; a direct refutation that is not certified | M8, C7 | `G4Query.specM8`, `runM8`, `c7` |
| The reply to a negative request, three kinds by type | M9, T4 | `NegReply.RuleSet`, `NegReply.NegReply`, `Unanswered`, `kind`, `refutes`, `no_certified`; `G4Query.rulesM8`, `t4`, `wrongFirst_fails`, `cut_noNodes` |
| Registration fixtures for the pair route; generated bundles audited | Criterion 2 | `G4Query` (`qp`); `GraphGen.addGenDef` (`bundle`); `AuditAll` |
| The tutorial | Criterion 3, T2 | `Cleap/Bridge/G4Tutorial.lean` |

## 116. Step V14 (TASK-V14.md): the joint reader for atoms of several terms; the independent-pair mutant; a first page

Follows `doc/TASK-V14.md`; report `doc/reports/REPORT-V14.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| The independent-pair mutant, unsound against the diagonal query from a computed round | R1, D1 | `V14Tests.ip_candidate`, `ip_unsound`, `t3_obs_diag` |
| The reader for an operand list, by induction, at one valuation; V11's single-term pair derived | R2, D2 | `PairEnvAtom.atom_reader`, `letProj_iff`, `linVal_eq_sumRead`, `GSAs`, `GCAs`, `GSA`, `GCA` |
| Generated joint source theorems and claims for a repeated field, two fields, opposite and zero coefficients | D3, T2 | `V14Tests` (`r2` to `r5`) |
| The source demand kept: by construction in the lift and the reader, by a check in the emitter; the mutant option refused | R3, T3 | `r4_L`, `r5_L`; `postedTerms`; `logic.pairSource.mutantDropCancelled` pins |
| Field decoding through the owner's laws; a field type without them refused by name | R4, T4 | `AtomField`, `pair_rootF`, `requireAtomField` |
| `HoleScalar` says what it is | R5 | `PairEnvKit.lean` doc comment |
| The first page: query, commands, statements; library imports only; in the audit | R6 | `Cleap/Bridge/FirstPage.lean`; inventory; `AuditAll` |
| Still refused, pinned | R7 | `V14Tests` (`k1`, `k2`, `k3`), `V11Tests` (`m6` to `m8`) |

## 117. Step V15 (TASK-V15.md): an instantiated summary is checked as a table; a callee at its delegated root

V15.1 to V15.5 complete; `doc/reports/REPORT-V15.md`. No statement of step V12 or V13 weakened (T5). A callee allocating at the root it receives is a use of that root by its owner; `Entry` is unchanged (REPORT-V15 F3).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| V15.1: the counterexample; every consumer of a table runs `check` | Q25 (W1, T1) | `exactCheck` (now runs `check`), `exactCheck_check` (`Cleap/Bridge/Regions.lean`); `hoRoot`, `v15_counterexample`, `v15DupOwner` (`Cleap/Bridge/V10Tests.lean`) |
| V15.1: the shape named | Q25 (W2) | `descentFault`; its message pinned on `hoRoot` |
| V15.2: one owner per region; a successful instantiation gives a table that passes `check` | Q25 (W3, W4, E1, T1) | `anchor`, `owns`, `pOwner`, `ownTable`, `rootUses`, `ownTable_check`, `instTableOf`, `instantiate_check`, `instantiate_table`, `instTable`, `instTable_ok`; `v15_t1`, `v15_e1_hoRoot`, `deepRoot` |
| V15.3: repeated identical uses merged | Q25 (W5, T2) | `canon`, `nodup_canon`, `allOK_canon`; `twiceListed`, `v15_t2` |
| V15.4: a summary tied to its closure; `resolved` only from a validated instantiation | Q25 (W6, E2, T3) | `Valid`, `VSum`, `Closure`, `Bindings`, `instantiateV`, `instantiateV_ok`, `instantiateV_valid`, `unique_binding`, `instantiateV_sound`; `kClosure`, `bGood`, `forged`, `v15_t3`, `v15_e2_hoLevel`, `v15_valid` |
| V15.5: production check and walker agree on function-valued arguments | Q25 (T4) | `recCallFault` (`Cleap/Meta/PairTarget.lean`, by type since PR 207); `mutHelper`, `mutWrap`, `mutConst` refused by `#logic_rec_supply` and `summaryOf`; REPORT-V15 F6 |
| One level of composition without unfolding the callee | Q25, D38 (W7, E3) | `callC`, `covers_suffix`, `callC_summary` (from `addC_summary`) |
| Axioms | L13 | Pins in `V10Tests.lean`: at most `[propext, Quot.sound]` |

## 118. Step P14 (TASK-P14.md): keys for a guarded value passed into a call

Report: `doc/reports/REPORT-P14.md`. No statement of P12 or P13 changed; nothing renamed.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| P14.1: sharing at a binding: producer once in its region, frame extended, consumer in its new region (Y1, Y2) | Q24, L19 (F2) | `KeyS.share`, `KeyS.bind_ext`, `KeyS.frame_mono` (`KicsLean/KeyShape.lean`); `f2_share` (`Cleap/Bridge/P12Tests.lean`) |
| P14.1: the walk names origins from the term and applies the rule where the plain walk fails; Y3 in its doc comment (Y4) | Q24, L19 | `origins`, `shareGoal`, `cleap_keys_shared` (`Cleap/Meta/Keys.lean`) |
| P14.2: a guarded value passed into a call has generated keys, scalar and pair | Q24, L19 (F1, T1) | `l3c.keyCons`, `l3b.keyCons`; the P13 pin flipped |
| P14.3: controls: a parameter read twice, two independent producers, a raw conflict refused, left field first | L19 (T2-T5) | `p14t2`, `p14t2b`, `p14t3`, `p14t3f`, `p14t3_sites`, `t4_not_keyCons` and the refusal, the `l3b` probe guard |
| The lifter invariant stays open; programs still without keys listed | L19 (K4, Y5) | REPORT-P14 F3, F4 |

## 119. Step E8 (TASK-E8.md): a failed generator leaves nothing; the claims command in three phases; exceptions with evidence

Complete; `doc/reports/REPORT-E8.md`. No statement changed; nothing renamed; no pin of generated code moved.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| E8.1: the 13 generators that emit several declarations, listed by entry point | D29, D41 (H1) | `multiDeclarationGenerators` (`Cleap/Bridge/E8Rollback.lean`); `#e8_rollback_complete` in `Cleap/Bridge/E8Tests.lean` |
| E8.2: one shared wrapper restores the environment and every extension on failure; no generator rolls back by hand | D29, D41 (H1, H2) | `Cleap/Meta/Atomic.lean` (`atomically`, `attempt`, `dryRun`, `restoringEnv`); every entry point in `Cleap/Meta/` and `GraphGen`; `scripts/test-checks.sh` §9 (`setEnv` only in `Atomic`); T1 in `Cleap/Bridge/E5Registration.lean` and `E8Tests.lean` |
| E8.3: `#logic_derive_claims` in resolution, validation, emission; claim-by-claim commit; raised heartbeat limit removed | D41 (H3, H4) | `ClaimPlan`, `resolveClaim`, `validateEmit`, `resolveCoverage`, `deriveClaims` (`Cleap/Meta/PairGen.lean`); T2, T3 in `E8Tests.lean` |
| E8.4: mismatch messages show the registered theorem's arguments beside the rebuilt ones, by role; transport named, not done | D41 (H6, H7) | `statementDiff`, `statementDiffLines` (`Cleap/Meta/Capability.lean`); T4 in `Cleap/Bridge/B8Diamond.lean`; pins in `B8Refusals`, `B8Bypass`, `V11Tests`, `V14Tests` |
| E8.5: a declared specialisation carries providers, reason, minimal client, combined test, and an agreement where operations differ | D42 (H8) | `Specialisation` (`Cleap/Std/Contract.lean`); C9, `specialisationEvidence` (`Audit/Contract.lean`); T5 in `Cleap/Bridge/E8SpecTests.lean` |
| E8.6: `kept` is `keptP` at the slice policy | H9 | `keptP`, `kept` (`KicsLean/BranchDelivery.lean`) |
| The axiom scan stays and still finds a recovery axiom | D29 (H5) | T6: `AuditFixtures/Recovered.lean`, `AuditFixtures/expected-audit.txt` |
## 114. Step NEG4 (TASK-NEG4.md): what a certified negative answer is; runs in claims; absence

Complete (NEG4.1 to NEG4.5); `doc/reports/REPORT-NEG4.md`. NEG3's statements unchanged but N6's rename (`IsComplement.decides` → `IsComplement.graph_or_answer_of_decidable`).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| NEG4.1 (N1): graph validity and evidence validity | D43 | `Valid` (graph), `Spec.ev`, `EvValid`, `EvValid.valid`, `evValid_true_iff` (`KicsLean/NegCertified.lean`); T1 `t1_valid`, `t1_not_evValid` (`Cleap/Bridge/NEG4Tests.lean`) |
| NEG4.1 (N2, B1): an evidence display yields `NegSound`, then the graph guarantee; a display of graph refutations yields none | D43, D41 | `EvDisplay`, `EvDisplay.negSound`, `EvDisplay.resultsSound`, `RefutationDisplay`, `EvDisplay.toDisplay`; `t1_not_negSound` |
| NEG4.1 (N3, B2): the upgrade under refutation completeness | D43 | `Valid.evValid_of_refComplete`, `Display.upgrade`; T2 `t2_upgrade` |
| NEG4.1 (N4): satisfiability apart from validity; a claimed witness is carried | D43 | `Witness`, `Witness.not_of_unsat`, `evValid_of_unsat`, `EvDisplay.Witnessed`, `Witnessed.rel`; T3 `t3_false`, `t3w` |
| NEG4.2 (N5): each run-specific row prints its run; the strong claim only for one run; conflicting registrations refused | D43 | `claimRun?`, `negClaimEntries`, `negClaimFind`, `#logic_neg_claims` (`Cleap/Meta/NegClaim.lean`); T4 (`mixed`, `single`) and T5 (`Cleap/Bridge/NEG4ConflictA.lean`, `NEG4ConflictB.lean`) pinned |
| NEG4.3 (N6, B3): an exact decision is the split with both soundnesses; the graph or its negation in `Prop`; no decider | D43 | `PosSound`, `ExactDecision`, `ExactDecision.signed`, `graph_or_not`, `not_both`; `atom_exactDecision`; rename in `KicsLean/Complement.lean` |
| NEG4.4 (N7): absence as the request of `Spec.noResult`; a semantic obligation, no snapshot | D43 | `Absent`, `absent_iff_not_noResult`, `absent_of_answer`, `Run.ofEvidence`, `negSound_ofEvidence`, `coversRules_ofEvidence` |
| NEG4.4 (N8, B4): absence licensed by a rule: a false guard atom in front of any body, by inversion | D43 | `AbsRule`, `AbsRule.excl`, `absCheck`, `absCheck_sound`, `absSpec`, `absRun`, `absent_of_check`, `absent_numGraph` (`Cleap/Bridge/NEG4Absence.lean`); `b4`, `b4_check`, `b4_request`, `b4_one` |
| NEG4.4 (N9, B5): an empty search of the positive rules refutes nothing | D43, L24 | `NegSound.no_answer_of_noRules`; `b5` on the open predicate |
| NEG4.4 (T6): the successor query: `(2, 4)` excluded, absence at `2` refused | D43 | `t6` |
| NEG4.5 (N10, B6, T7): the runtime atom reaches the bounds procedure with meaning and the natural-number domain kept; refusals by name | D43, D9, D37 | `toLin`, `Refusal`, `toLin_truth`, `toLin_truth_xAt`, `emptyOnNat_false`, `ofLin`, `toLin_ofLin` (`Cleap/Bridge/NEG4Atom.lean`); `t7_negX`, `t7_xLeNeg1` |
| Criterion 1: no classical axiom in B1–B6 | L13 | `#print axioms` pins (at most `propext`) |

## 120. Design round after steps V13, V14, V15, P14, NEG4, G3, E8 and G4 (19 December)

Follows `doc/REVIEW-G3-NEG4-G4-V14-V15-P14-E8.md`. Design text only; eight briefs. Sections 121 to 128 are reserved for R1, G5, A1, G6, V16, U1, E9 and P15, in that order.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| Where a public interface is declared, preservation of the input-output relation is the primary criterion; closed claims by hiding; no silent fallback | D41, L17 | Review, judgement; `qaM_refused` (`Cleap/Bridge/G4Query.lean`); `doc/TASK-G6.md` U6 |
| A ledger of what is generated, proved by hand, and proposed | D41 | Review, last paragraph; `doc/TASK-R1.md` criterion 3 |
| The rule named is the rule proved: rules indexed by name | D43 | Lean 4.25.0, no axioms: a checker with its labels exchanged meets `absRule?_sound`'s statement; `doc/TASK-R1.md` P1 |
| An operational explanation has an origin: the reply from a request and one run report | D43, D36 | Lean: two cut replies differing in stage have one type and kind; `doc/TASK-R1.md` P5, P6 |
| "No certificate found" apart from "no rule applies" | D43 | `doc/TASK-R1.md` P7 |
| Answers carry witnesses; a certificate's name is data with its proof | D43 | `doc/TASK-R1.md` P9, P10 |
| A private extension keeps public agreement; for each input and each answer a realisation | D41, D34 | Lean: no single witness at `x = 2`; a changed input admits 1; `doc/TASK-G5.md` E1, E2 |
| Absence rules as inversion laws; a private binding needs every witness excluded | D43 | Lean: `1 ≤ y ∧ y ≤ 0` against `1 ≤ y ∧ y ≤ 1`; `doc/TASK-A1.md` L1 to L7 |
| Bounds with false and intervals; the decoding premise kept | D43, D9 | Lean: `2 * x = 3`, `2 * x = 4`; `doc/TASK-A1.md` L8 to L10 |
| One representation of a public binder: footprint, decoder, realiser, composition | D43, D41 | REPORT-G3 F3; `doc/TASK-G6.md` U1 |
| Reading once, combining and discarding are three obligations; the operand check stays | D34 | REPORT-V14 F2 |
| Coverage by a summary can't see a missing allocation; a precise trace | Q25 | Lean (`propext`): `covers_drop_child`; `doc/TASK-V16.md` T1 |
| A closure's description emitted with the lift and connected to it | Q25, Q24 | REPORT-V15 F8; `doc/TASK-V16.md` T3, T4 |
| The user layer; a readable graph generated as an equivalence | Q26, L15, L17 | REPORT-V14 F6, REPORT-G4 F6; `doc/TASK-U1.md` |
| Registration and rollback as two tests per elaborator; a client's view by name | D29, D42 | REPORT-E8 section 5; `doc/TASK-E9.md` |
| Programs without keys in three classes; a search heuristic licenses no merging | Q24, L19 | REPORT-P14 F4; `doc/TASK-P15.md` |

## 121. Step R1 (TASK-R1.md): one generated negative request, with an explanation that can be trusted

Complete (R1.0 to R1.6); `doc/reports/REPORT-R1-NEG.md` (the brief's `REPORT-R1.md` is the earlier step R1's report). No claim statement changed; nothing renamed; `Unanswered.cut` removed.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| R1.1 (P1, A1): rules indexed by name; the checker's theorem names the rule; `AbsRule` by forgetting | D43 | `AbsRuleN`, `AbsRuleN.forget`, `absRule?_soundN`, `absRule?_sound` (`Cleap/Bridge/NEG4Absence.lean`); `NamedChecker`, `libChecker` (`Cleap/Bridge/NegTable.lean`) |
| R1.1 (P2, A2): each rule reads only the interface, one lemma | D43 | `NegQuery.absRuleN_invariant`; `RuleSet.invariant` (`Cleap/Bridge/NegReply.lean`) |
| R1.2 (P3, P4, A5): a declared table; the specification derived; the two claims generated and registered against the reply's run | D43, D41 | `Table`, `NegQuery.spec`, `rules`, `run`, `run_negSound`, `run_coversRules`; `Run.ofNegEv` (`KicsLean/NegCertified.lean`); `#logic_neg_table` (`Cleap/Bridge/NegTableGen.lean`); `#logic_neg_claims qa.negSpec` pinned (`Cleap/Bridge/R1Client.lean`) |
| R1.3 (P5, P6, P9, P10, A3): the reply from a request and one run report; cuts beside the outcome, of that round by type; a witness for a certified reply | D43, D36 | `Request`, `RunReport`, `RunReport.cuts`, `Answer`, `Outcome`, `Explains`, `reply`, `certified_rel`, `excluded_noRule`, `noRule_true`, `noCertificate_true`, `reply_cuts`, `Answer.cuts_stage` |
| R1.4 (P7, P8, A4): "no rule applies" only from an exact checker; "no certificate found" from an inexact one; exactness is not refutation completeness | D43 | `NamedChecker.exact`, `absRule?_exact`, `AbsRuleN.unique`, `onTable_noRule`; `a4` |
| R1.5: the four faults, verbatim | D43 | T1 `swapped_not_indexed` and the pinned refusal; T2 `t2_typing`, `t2_foreign`; T3 `t3`; T6 `t6`, `t6_direct` (`Cleap/Bridge/R1Tests.lean`); T4 `t4_noRule`, `t4_excluded` |
| R1.6: the client: the table and commands, no hand `Spec`, `RuleSet` or `NegReply` | D41 | `Cleap/Bridge/R1Client.lean`: `t5`, `t4`, `#logic_neg_show` pins; G4's hand replies removed (`Cleap/Bridge/G4Query.lean`) |
| P11: registration and rollback for both commands | D29 | `#registration_check`, `#e8_rollback` in `R1Tests.lean` |
| Axioms | L13 | Pins: at most `[propext, Quot.sound]` |

## 123. Step A1 (TASK-A1.md): absence by inversion, a library of rules; bounds with false and intervals

Complete (A1.1 to A1.4); `doc/reports/REPORT-A1.md`. Indexed by a certificate tree (R1 not merged when the step began); NEG4's T7 pins follow the new translation.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| L1: each rule an inversion lemma with its exclusion over total values; one relation indexed by the certificate that proves it | D43 | `Cert`, `AbsRuleA`, `AbsRuleA.excl`, `AbsRuleA.ofAbsRule`, `Excl` (`Cleap/Bridge/AbsRules.lean`) |
| L1: invariance under public agreement, every rule and one lemma per rule of C1 | D43, D41 | `invariant`, `fail_invariant`, `choice_invariant`, `guardJoint_invariant`, `letFree_invariant` |
| A1.1, C1 (L2, L3, L4): failure, choice of two absent alternatives, jointly unsatisfiable leading atoms; a guard before an absent body | D43 | `fail_excl`, `choice_excl`, `leadAtoms`, `leadAtoms_holds`, `guardJoint_excl`, `guardBody_excl`; `c1_fail`, `c1_choice`, `c3_no_single`, T2 `t2` (`Cleap/Bridge/AbsTests.lean`) |
| A1.2, C2 (L5): a private binding, one certificate for every admissible value, by a checked procedure on the atoms' bounds | D43, D9 | `letFree_excl`, `split`, `srcLin`, `srcLin_truth`, `Lin.meet`, `Lin.meetAll`, `Lin.isEmpty`, `bounds`, `jointEmpty`, `jointEmpty_sound`, `jointEmpty_complete` |
| A1.2, C3: `let y := free; 1 ≤ y &> y ≤ 0 &> body` absent at every input, for any body | D43 | `c3_rule`, `c3_excl`, `c3_checker`, `c3_absent`, `c3_absent_spec`, `outer_checker`; T1 `t1_not_absent` |
| A1.3, C4 (L6, L7): a pair without a total result; a match on a number variable by its selected branch | D43 | `pairFst_excl`, `pairSnd_excl`, `caseZero_excl`, `caseSucc_excl`; T3 `t3`, `c4_case`, `c4_caseSucc` |
| The checker returns a certificate and the relation is proved at it | D43 | `guardHead?`, `absCert?`, `absCert?_sound`, `absCert?_excl`; `absNegA`, `absSpecA`, `absRunA`, `absent_of_cert`, `absent_numGraph` |
| A1.4, C5 (L8): `Lin` with false and intervals; the complement a list of alternatives | D43 | `Lin.ff`, `Lin.iv`, `Lin.compl`, `Lin.compl_spec`, `Lin.negHolds_iff` (`Cleap/Bridge/NEG3Complement.lean`); `c5_compl` |
| A1.4, C5 (L9, L10): an equality to a singleton or false; another ID refused; the decoding premise kept | D43, D9, D37 | `boundEq`, `divSingleton`, `boundEq_holds`, `boundRel`, `toLin`, `toLin_truth`, `ofLin`, `toLin_ofLin` (`Cleap/Bridge/NEG4Atom.lean`); T4 `t4`, `t4_meaning`, `c5_src`; T5 `t5_runtime`, `t5_source` |
| T6: NEG4's and G4's absence tests unchanged | D43 | `Cleap/Bridge/NEG4Tests.lean`, `Cleap/Bridge/G4Query.lean` |
| Criterion 1: no classical axiom | L13 | `#print axioms` pins (at most `propext`); `scripts/check-classical.sh` lists both new modules |

## 122. Step G5 (TASK-G5.md): a private witness beside a public input

Follows `doc/TASK-G5.md`; report `doc/reports/REPORT-G5.md`. G5.0 to G5.4 complete; G5.4 by hand (generation is a recorded follow-up, Fable's ruling).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| What happens today, pinned: the number route accepts the example; the pair route refuses three shapes | G5.0 | `G5Query` §G5.0 (`le`, generated); `G5Pair` §G5.0 (`pqProj`, `pq`, `pqN`) |
| Coverage in the order "each input, each answer, a compatible realisation"; the swapped order refuted | E1, G5.1, T1, T2 | `KicsLean.Graph.GraphCovers` (unchanged); `G5Query.rep_unique`, `t1_two`, `t1_three`, `t1_none`, `t1_different`, `WitnessFirst`, `not_witnessFirst` |
| What an extension keeps | E2 | `GraphPair.PubExt` (`agree`, `earlier`, `dom`), `PubExt.earlier_of_agree` |
| The rule with an extension; `env_at` its identity instance; `env_core`, `env_at` unchanged | E3, B1, G5.2, criterion 2 | `PairEnvJoint.CompletesUpTo`, `RealisesUpTo`, `env_ext`, `overAt`, `realises_at`, `env_at_of_ext`; `G5Query` (`type_of%` by `rfl`) |
| The realisation of one private unknown keeping E2 | E2, E6, G5.2 | `GraphPair.overPriv`, `realises_priv`; on the example: `G5Query.le_ext` |
| An extension that may change the public root: refused | T3 | `G5Query.t3_mutant_covers`, `t3_not_graph`, `t3_refused`, `t3_real` |
| Soundness unchanged in shape; the private unknown existential | E4 | `GraphPair.graphSound_of_readers_priv`; `G5Pair.graphSoundP` |
| Coverage with a private unknown, late rounds and stopping kept | E3, E5, G5.4 | `GraphPair.graphCovers_of_readers_ext`; `G5Pair.graphCoversP` |
| The example, generated; the user's statements at each `x` | B2, G5.3 | `G5Query.le.soundAt`, `le.coversAt` (generated by the number route) |
| An atom on a projection and a scalar unknown (reader) | B3, G5.4 | `PairEnvAtomMixed.postedTermsM`, `atom_readerM`, `scalar_read`, `GSAm`, `GCAm` |
| The pair shape, by hand, with asymmetric data | B3 | `G5Pair.soundAtP`, `coversAtP`, `covers22`, `covers33`, `not_graph11`, `refused11` |
| G4's tutorial and tests unchanged | T4 | full build (`G4Tutorial`, `G4Query` untouched) |

## 126. Step U1 (TASK-U1.md, PR 223): the user layer

Complete (U1.1 to U1.5; G1, G2, G3; T1 to T5); `doc/reports/REPORT-U1.md`. The earlier step U1's report is `doc/reports/REPORT-U1-run.md` (§50). No existing generated statement changed; the new generated declarations are recorded and rolled back on failure.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| U1.1: `N` and its lift in the library namespace `Cleap.Std`, owner module `Cleap/Std/Peano.lean`; a one-round alias in `Cleap.Tests` | V1 of `doc/TASK-U1.md`; L15 | `Cleap.Std.N`, `export Cleap.Std (N)` (`Cleap/Std/Peano.lean`); qualified uses renamed (REPORT-U1 D1) |
| U1.2: the source term printed with the skeleton's binder names; stable suffix rule `x`, `x_1`, …; the full term by option | V2; L17 | `fresh`, `nameByType`, `pr`, `printQuery`, `#logic_print`, `cleap.print.full` (`Cleap/Bridge/Printer.lean`); T1 in `Cleap/Bridge/U1Tests.lean` |
| U1.3: short reports by default (binders with types and order, observation, assumptions per claim, missing claims with reasons); long reports by option | V3; L17 | `cleap.messages.long`, `Messages.long`, `Report` (`Cleap/Meta/Messages.lean`); `shortClaimsReport` (`Cleap/Meta/PairGen.lean`); `graphShort` and the request reports (`Cleap/Bridge/GraphGen.lean`, `GraphGenPair.lean`); `#logic_pair_source` short form (`Cleap/Meta/PairEnvEmit.lean`); T2, T3 |
| U1.4: deterministic terms evaluated to an approximant; guards of atoms read as `Nat` arithmetic | V4, V5; Q26 | `PD`, `dev`, `derives_iff_dev`, `guards`, `readGuards`, `atom_le_iff`, `atom_eq_iff` (`Cleap/Bridge/GraphRead.lean`) |
| U1.4: `q.graph_iff` generated on both routes; refusal by name outside the fragment | V4; Q26 | `emitGraphIff`, `readAtom`, `readResult`, `peelGuards`, `graphIffLine` (`GraphGen.lean`); `runGraphPair` (`GraphGenPair.lean`); G1 `graph_iff_generated` (`Cleap/Bridge/G4Query.lean`); T5 in `U1Tests` |
| U1.4: soundness and coverage restated through `q.graph_iff` | V4; Q26 | `emitRead`, `emitReadIf`, `readName`; `q.soundAtRead`, `q.coversAtRead`; G2 (`G4Query`, `G4Tutorial`), G3 (`U1Tests`, `G3Query`) |
| T4: G4's hand theorem as reference only | T4 | `qa.graph_iff_hand` (`G4Query`) |
| U1.5: the two pages on the above | criterion 1 | `Cleap/Bridge/FirstPage.lean`, `Cleap/Bridge/G4Tutorial.lean` |
| Registration and rollback for the changed commands | criterion 2; D29 | fixtures in `U1Tests` (number route) and `G4Query` (pair route); `#logic_print` in `Cleap/Bridge/E5Registration.lean`, 47 entry points in `Cleap/Bridge/E9Tests.lean` |
| Axioms at most `propext`, `Quot.sound` | criterion 3; L13 | `#print axioms` pins in the pages and `U1Tests` |

## 124. Step G6 (TASK-G6.md): one representation of a public binder

Follows `doc/TASK-G6.md`; report `doc/reports/REPORT-G6.md`. G6.1 to G6.5 complete; one elaborator per graph command; G6.5 and T2 by hand. The owner-scan amendment (REPORT-G6 F4) amends E5.2's J4 and awaits Tim's confirmation.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| A typed binder: footprint, decoder with agreement, realiser with typing, decoding and frame laws | U1, D1, G6.1 | `Binder.Binder` |
| A binder per pick; composition by disjoint footprints | U1, D1, G6.1 | `Binder.Binders`, `Binders.Disjoint`, `setAll_frame`, `setAll_typed`, `dec_setAll`, `dom_setAll` |
| Soundness and coverage of a selection of binders | D2, G6.2 | `Binder.soundAt_binders`, `coversAt_binders`, `coversAt_binders_dec`; `GraphPair.soundAt_env`, `coversAt_env` over any representation |
| The number and pair routes as instances; G3's and G4's statements as corollaries, unchanged | U3, D1, D2, G6.2, T5 | `numB`, `NumSel.binders`, `queryN_eq_envQuery` (`rfl`), `soundAtN`, `coversAtN`; `holeB`, `pairB`, `pairBinders`, `coversAt_pair`; generated `soundAt`/`coversAt` of G3, G4, G5 (full build) |
| The pair readers out of the examples; no library module classified with the examples by an import | U4, G6.3, criterion 1 | `Cleap/Meta/Inventory.lean` (bridge); `BitType`; `lake exe inventory` |
| An owner's bridge part for bridge classes (amends J4; Tim to confirm) | G6.3 (Fable ruling) | `LiftOwner.bridgeModules`, `ownerDecision`, `OwnerFinding.bridgePart`; `G6Tests` (`prodDecision`, negative pin) |
| No bridge-class data in the graph claims | G6.3 (Fable ruling) | generated `q.env` from `pairAt`; `G6Tests` (`reachedConsts` pins) |
| One elaborator per graph command, dispatch on the binder type; a recognised request gives its proof's error | U5, G6.4, T3 | `GraphGenPair.elabLogicGraph`, `elabLogicGraphSound`, `elabLogicGraphCovers`, `graphRouteExt`, `jointPartsFor`; `G6Tests` T3; `G5Pair` (prefix) |
| A failed graph request advertises no graph capability; the sibling claim stays | U6, T4 | `Atomic.checkpoint "readers"`; `G6Tests` T4; `E8Rollback.injectionPoints` |
| Both import orders give the same messages | T1 | `G6OrderA`, `G6OrderB`; `scripts/test-checks.sh` §11 |
| A number binder with a pair result; a pair binder with a number result | T2 | `G6T2.A` (`soundAtA`, `coversAtA`, `covers37`, `refused17`), `G6T2.B` (`soundAtB`, `coversAtB`, `covers5`, `refused2`) |
| A number and a pair input in one query, asymmetric data; the commands still refuse mixed inputs | D3, G6.5, U7 | `G6Mixed` (`soundAtM`, `coversAtM`, `covers2`, `refused5`); `G6OrderA`/`B` (`qm` refused) |
| Registration and injected failures for every remaining elaborator | criterion 3 | `E8Rollback.multiDeclarationGenerators`, `E5Registration`, `E9Tests`; `Audit/Registration.lean` (`exampleGeneratorModules` holds only R1's `NegTableGen`) |

## 125. Step V16 (TASK-V16.md): a closure's description emitted with the lift; an allocation traced through instantiation

V16.1 to V16.5 complete; `doc/reports/REPORT-V16.md`. No statement of step V13 or V15 weakened (T6). Fable's ruling of 20 December (no escalation): a closure the lifter builds is rebased, bound like a named callee (`bindRebased`); T4 is two checks, an identity equation (T4a) and a semantic conformance (T4b).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| V16.1: the coarse composition lemma, named as coarse | Q25 (T1 coarse, F1) | `instUse_spec`, `instantiate_from`, `covers_instantiate` (an iff), `covers_callee`, `covers_drop_child`, `covers_instantiateR` (`Cleap/Bridge/Regions.lean`); `v16_t1_coarse`, `v16_t1_named` (`Cleap/Bridge/V10Tests.lean`) |
| V16.2: every callee entry traced to its image, path kind and owner | Q25 (T1 precise, T2, F2) | `PathKind`, `renameSelf`, `rebase`, `Image`, `images`, `ownerOK`, `traceCheck`, `ownerOK_of_mem`, `images_mem`, `traceCheck_of_instantiate`, `find_env_fn`, `instantiateV_trace`; `v16_t1_precise`, `v16_t1_named`, `v16_trace_hoLevel` |
| A closure that takes its own supply per application, bound as a named callee | Q25 (Fable's ruling Q1) | `rebasedName`, `rebaseUse`, `bindRebased`, `instantiateR`, `covers_map`, `covers_bindRebased`; `twiceSum`, `lamSum`, `v16_twice` |
| V16.3: the lifter records each sub-supply use when it allocates it | Q25, Q24 (T3) | `UseRec`, `SiteRec`, `LiftSummary`, `liftSummaryExt`, `noteUse`, `freshLam` (`Cleap/Meta/CaseTree.lean`); recording in `siteSupply`, `liftValueApp`, `liftLambda`, choices, logic variables, `=:=`, `atom!`, calls, auxiliaries (`Cleap/Meta/Lift.lean`); `f.ctxR` unchanged |
| V16.3: summaries emitted as recorded declarations | Q25, D29 (T3, criterion 2) | `#logic_summary` (`elabLogicSummary`, `emitSummaries`, `summaryOfRecs`, `useOfRec`, `Cleap/Meta/PairTarget.lean`); registration and rollback fixtures (`Cleap/Bridge/E5Registration.lean`, `Cleap/Bridge/E8Rollback.lean`) |
| T4a: emission against the walker | Q25 (T3, test T4) | `sameUses`, `emittedAgrees`; equal on `addC`, `addTwo`, `addD`, `twoHaz`, `twiceF`, `coinsAt`, `usePartial`; `useTwice`, `lamRec` explained (REPORT-V16 F3) |
| V16.4: a closure's description tied to the closure (T4b) | Q25 (T4, F3) | `ConformsRef`, `kRef`, `kDesc`, `kRef_conforms`, `v16_f3` |
| Test T2: exchanged descriptions pass structure, fail conformance | Q25 (T4) | `kRef_not_conforms`, `kSwapped`, `v16_t2` |
| Test T3: the partial-application mutant | Q25 (T6) | `mutConst_G_eq`, `mutConst_eq_addTwo`, `stTwo_local`, `addTwo_summary`, `v16_t3_conforms`; `#logic_summary mutConst` refused; `recCallFault`, `sharedRecSupply` kept (REPORT-V16 F2) |
| V16.5: the originating binding of each use, recorded beside the summary | Q24 (T7, test T5) | `SiteRec.origin`, `u.origins`, `u.lam<i>.origins`; `coinsAt`, `v16_t5`, `lamCoins`, `v16_t5_lam` |
| F4: owner numbers internal | Q25 (T8) | `ownRel`; `v16Reordered`, `v16NamedReordered`, `v16_f4` (by `decide` on two fixtures) |
| Axioms | L13 | Pins in `V10Tests.lean`: at most `[propext, Quot.sound]` |

## 127. Step E9 (TASK-E9.md): the new elaborators: registration, rollback, and what a client sees

Complete; `doc/reports/REPORT-E9.md`. No statement changed; nothing renamed; no pin of generated code moved (coverage counts unchanged).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| E9.1: the generator modules the inventory lists with the examples are enumerated; a module of `Cleap.Meta` or `Cleap.Bridge.*Gen*` with an entry point outside the enumeration fails | D29 (W1, criterion 1) | `exampleGeneratorModules`, `isGeneratorNamed`, `outOfScope`, `#registration_scope` (`Audit/Registration.lean`); 46 entry points and `#registration_complete` in `Cleap/Bridge/E9Tests.lean`; self-test `scripts/test-checks.sh` §6 |
| T1: `#logic_pair_source` with a declaration left unrecorded fails the registration check; the fix passes | D29 | `cleap.test.dropRecord`, `Atomic.recordable`, `PairGen.addGenTheorem`; `E9Tests` |
| E9.2: injected failures after the first declaration and after a bundle, inside the pair elaborators; rollback for the generators emitting one declaration | D29 (W1, W2) | `cleap.test.injectAt`, `Atomic.checkpoint` (`Cleap/Meta/Atomic.lean`), calls in `addGenTheorem` and `GraphGen.addGenDef`; `#e8_rollback … at "p"`, `injectionPoints`, `singleDeclarationGenerators`, `#e9_injection_complete` (`Cleap/Bridge/E8Rollback.lean`); T2 in `Cleap/Bridge/G4Query.lean` and `E5Registration.lean` |
| E9.3: an importing client checks its claims, providers and generated declarations by name; equal counts with one changed line fail | D29, D42 (W3, W4) | `clientView`, `#client_expect`; T3 and T4 in `E9Tests` |
| E9.4: test-only options set only in fixtures, by a text check that proves nothing about clients | D29 (W5) | `scripts/test-checks.sh` §10 with T5; `doc/CHECKS.md` CT2 |
| E9.5: `statementDiff` says whether heads or argument counts differ, and shows both statements | D41 (W6) | `StmtMismatch`, `statementDiff`, `statementDiffLines` (`Cleap/Meta/Capability.lean`); T6 in `E9Tests`; pins in `CapabilityFixtures`, `ClaimsTypingTests` |
| E9.6: a generated term with a matcher that belongs to no declaration is refused at emission | D29 (W7) | `checkNoOrphanMatcher` (`Cleap/Meta/PairTarget.lean`), called by `addGenTheorem`, `GraphGen.addGenDef`; `E9Tests` |

## 128. Step P15: the programs without keys classified; the tier 2 combinators' keys (20 December)

Complete (P15.1 to P15.4); `doc/reports/REPORT-P15.md`. Fable's ruling on the cause (no escalation): the tier 2 combinators, recorded as a disagreement with X3's wording. No P12, P13 or P14 statement changed.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| P15.1 (X1, X2, T1): the inventory in three classes, with other evidence per cause, pinned with its revision | Q24, L19 | `KeysGap`, `keysInventory`, `keysInventoryTable`, `#logic_keys_inventory` (`Cleap/Meta/Keys.lean`); `Cleap/Bridge/P15Inventory.lean`; registration fixture in `Cleap/Bridge/E5Registration.lean` |
| P15.2 (X4, T2): one value read twice shares one payload; two identical-looking producers get disjoint regions; a merging proof is refused by the kernel | Q24, L19 | `twinOne_term`, `twinOne_share`, `twinTwo_term`, `twinTwo_disjoint`, `mutantRun` (`Cleap/Bridge/P15Tests.lean`) |
| T3: one key, two payloads, still refused | Q24 | `t4_not_keyCons`, `t2_not_keyCons` restated in `P15Tests` |
| P15.3 (X3, H1): making a value known re-posts a part of its posts, then one continuation's; the combinators' key rules; transport to connected types | Q24, L19, R3, R4 | `PostsVia`, `KnownPosts`, `EmbedPosts`, `KeyS.known`, `KeyS.known_self`, `rigid1_keys` … `rigidCond2b_keys_self`, `KeyS.embedded` (`KicsLean/KeyShape.lean`); `instKnownPosts`, `instEmbedPosts` (`connectKeys`); `rigidHeads`, `occurrences` (`origins`) |
| T4: before and after by class | Q24 | REPORT-P15 §1; the pinned table |
| P15.4 (X5, H2): a continuation needed at an extended frame; the local lemma, enough by hand | L19 | `rec1_G_keys_ext`, `rec1_L_keys` (`P15Tests`); REPORT-P15 F4 |
| X6: K4 open; which class would falsify it | Q24 | REPORT-P15 F5 |
| Acceptance 2: owner scan, contract check | D29, D42 | `Cleap/Std/Contract.lean` (Bool's "generator facts" row); `lake exe coverage` |

## 129. Design round after steps A1, E9, G5, R1, V16, P15 and G6, with U1 in review (20 December)

Follows `doc/REVIEW-R1-A1-G5-G6-V16-P15-E9-U1.md`. Design text only; eight briefs. Section 126 stays reserved for U1 (pull request 231). Sections 130 to 137 are reserved for E10, R2, U2, M1, G7, A2, P16 and V17, in that order.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| The next milestone: one bounded private query through the public commands | D41, D43, Q26, L17 | Lean: `G x v ↔ x ≤ v ∧ v ≤ 3`, and its values at 2, 3, 4; `doc/TASK-M1.md` |
| A minimal importing client per milestone | D41, L15 | Review, last paragraph; `doc/TASK-M1.md` N1 |
| A checker that knows its table; names as a list, one tree per name; a table selects roots | D43 | Lean 4.25.0: `absCert?` on a pair of two failures returns the left certificate, and the right one is valid (no axioms); `doc/TASK-R2.md` B1 to B6 |
| Conclusion and knowledge as two fields; a proof's scope shown | D43 | `Status`, `NamedChecker.exact` read; `doc/TASK-R2.md` B7 to B9 |
| "Unattainable" only with the converse decoding law | D43, D41 | `Outcome.unattainable` read; `doc/TASK-R2.md` B10, B11 |
| One graph record shared by the positive and negative generators | D43, D29 | `doc/TASK-R2.md` B12 |
| A case-split certificate under a private binding; a joint contradiction for two unknowns; refusal apart from falsity | D43 | `AbsRuleA.letFree` read; `doc/TASK-A2.md` |
| Three conditions of a private extension kept apart; mixed routes generated against hand targets | D41, D34 | REPORT-G5; `doc/TASK-G7.md` H1, H4 |
| Disjoint footprints as independent assignability; a footprint as a sufficient set of reads | D41, D43 | REPORT-G6; review, G6 items 1 and 2 |
| An owner's listed bridge part may hold instances of a bridge class | D42 | REPORT-G6 proposal 3; `doc/TASK-E10.md` A6, A7 |
| An optional generated theorem is found by its record | D29, Q26 | `emitReadIf` read on `45a10cf`; `doc/TASK-E10.md` A1, A2 |
| A traversal that runs out of fuel fails | D29 | `reachedConsts` read; `doc/TASK-E10.md` A3 |
| The readable graph by evaluation over approximations; how it extends | Q26, L17 | REPORT-U1 F1; `doc/TASK-U2.md` |
| Equal outputs, inclusion of sites and construction history as three claims; comparison up to a consistent renaming | Q25 | Lean, by `decide`: `sameUses` accepts two summaries with different identity sharing; `doc/TASK-V17.md` |
| Continuation hypotheses over compatible future frames; the re-post law's scope | Q24, L19 | REPORT-P15; `doc/TASK-P16.md` |
| An inventory pin records its revision and import set | Q24, D29 | `P15Inventory.lean` (212) against REPORT-P15 (206); `doc/TASK-E10.md` A5 |

> **Frozen at section 129 (20 December).** Later entries are files in `doc/trace/`, one per step; see `doc/trace/README.md` and `doc/CHECKS.md`, "Integration rules".
