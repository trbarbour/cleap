# Report: step S7 (the switch: the search reads references through representatives)

18 December 2026 · brief: `doc/TASK-S7.md` · design: `doc/DESIGN.md` D36, D37, D41, L14, L17, L19, Q27 · code: `KicsLean/Canonize.lean` (new), `KicsLean/AtomTheory.lean`, `KicsLean/Branch.lean`, `KicsLean/BranchSearch.lean`, `KicsLean/BranchPrune.lean`, `KicsLean/StoreBuilt.lean`, `KicsLean/Legal.lean`, `KicsLean/Derive.lean`, `KicsLean/AliasBranch.lean`, `Cleap/Meta/Legal.lean`, `Cleap/Meta/Connect.lean` (legality part), `Cleap/Bridge/T6Run.lean` · tests: `KicsLean/S7Matrix.lean` (new), `KicsLean/AliasMatrix.lean` · trace: `doc/TRACE.md` §71

**Status: complete, S7.0 to S7.4.** Every theorem of the brief (Z1 to Z7) is proved and every test (I1 to I6) is pinned. `Certified`, `ModelCert` and every statement of `Cleap/Bridge/Statement.lean` are unchanged (the file has no diff). Fable was not consulted: nothing was a difficulty, the one design question (X1, map or expansion) was settled by the brief's preferred route, and the findings below are proposals for the next design round, not blockers.

- Every new theorem depends on at most `propext` and `Quot.sound`; the axioms are pinned. `KicsLean/Canonize.lean` and `KicsLean/S7Matrix.lean` are on the migration list and imported by the root module. All checks of `doc/CHECKS.md` pass: C1 (295 files clean), C2 (`lake build --wfail`), C3 (R9: 12293 declarations, 0 need `Classical.choice`; 10810 declarations, no violations), C4, C6, C7 (167 modules), CS1.
- The audit pins moved only by count: the bind-guard rule adds generated legality proofs (for example 2401 → 2420 generated proofs in `Cleap/Tests/Audit.lean`, 364 → 370 constants in generated inductive groups).

> **The switch needed no change of public statement.** The search admits a reference when it is reachable through representatives, builds the store over the canonized log, and hands back the canonical model expanded to the raw columns. The expansion meets `ModelCert` at the raw columns (X1 by expansion; no map travels with the witness). Every alias-freedom premise of steps S4 and S5 went, and `=:=` is now legal, so `t6`'s fuel-0 root check is gone.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| Z1: the mismatch (S7.0) | Done, pinned | `S7.z1`, `S7.z1_admitted` (`KicsLean/S7Matrix.lean`) |
| I1: M1 to M7 through the witness stream, before the switch | Done | `S7.beforeSwitch` (pinned by S7.0, kept as data); `runv` runs `searchIStages` with the reference schedule (interval closer), indices 0 to 5 |
| Z2: the column map is total on the raw columns; the expansion meets `ModelCert` | Done | `AtomLog.colMap`, `AtomLog.expand`, `length_colMap`, `colMap_lt` (totality), `expand_cert` (`KicsLean/Canonize.lean`); `exactStoreA_expand` (`KicsLean/AliasBranch.lean`) with `exactStoreA_complete`'s valuation |
| X2: one change (S7.2) | Done | Admission `LinAtom.refsOK` reads `reachB` (`AtomTheory.lean`; the old check kept as `refsScoped`); `refusalOf_deadField_iff` reads reachability; `Branch.Valid.refs` uses `Reach []`; `leafLabel` builds `exactStore` on `b.clog` (the canonized log) and outputs `.witnessed (b.log.expand b.map m)` |
| Z3: soundness of the switched search; fewer refusals | Done | `branch_sound` (statement unchanged); `LinAtom.refsOK_of_scoped` (every atom admitted before is admitted now, on every well-scoped map), `LinAtom.refsOK_extends` (admission monotone under every extension, aliases included) |
| Z4: witnessed labels through the canonized store | Done | `branch_witnessed` (via `Branch.Valid.allTrue_clog`), `leafLabel_some_of`, `leafLabel_some` (now with `b.Valid S`), `exactStore_of_valid` (exists for every valid branch, on `b.clog.cols`) |
| Z5: `searchIStages_cert`, `Certified.of_good_typed`, statements unchanged | Done | `searchIStages_cert` (`StoreBuilt.lean`), `Certified.of_good_typed` (`Statement.lean`, no diff); `IndexedRounds.branch_witnessed_model` reads the expansion through `expand_cert` |
| Z6: run theorems and derivation without the alias-free premise | Done | `run_witnessed_any`, `run_stream_stop_any` (statements unchanged); `derivation_of_semA`, `derivation_of_semA_legal`: `NoAssume`, `DInv.noAlias` and the `hA` field of `LegalProbe` are deleted; `ScopeIn.pick` and `AtomRefs.refsOK` go through `InScope.reach` |
| X5: the earlier results as the special case | Done | `LinAtom.refsOK_eq_scoped`, `reach_iff_scopedIn`, `reachB_eq_scopedInB`, `Branch.valid_iff_scoped`, `Branch.Valid.canonize`, `canonize_noAlias`, `colMap_noAlias`, `expand_noAlias` (alias-free: the canonized log is the log, the column map is the identity, the expansion is the model) |
| I2: the matrix after the switch | Done, pinned | `#guard`s in `S7Matrix.lean`; table below |
| Z7: the bind-guard rule (S7.3) | Done | `Legal.bind` constructors, `LegalShape.bind`, `LegalS.bind`, `bind_rule_sound` (from `DecisionMap.Reach.extends`); continuation lemmas `N.L.unify_lg`, `Bool.L.unify_lg` and generated `T.L.unify_lg` (`Cleap/Meta/Connect.lean`); the walker composes `LegalS.bind` (`Cleap/Meta/Legal.lean`); `#logic_legal u1` now `legal: u1.legal` (`Cleap/Tests/S5Legal.lean`) |
| Z7: `t6.legal` at every fuel; `t6` without `t6_rootOK` | Done | `t6.legal : ∀ n, LegalS t6.ctx [] (t6.L n Supply.root)` (generated); `t6_derivation` uses `derivation_of_semA_legal … (LegalS.refsLegal (t6.legal 0))`; `t6_rootOK` and `t6_rootRefs` deleted (`Cleap/Bridge/T6Run.lean`) |
| I3: canonical columns in another order than the raw | Done | `S7.tI3`: raw columns `[x.0, z, y]`, canonical `[z, x.0]`, canonical model `[1, 0]`, witness `[0, 1, 0]` in the raw order; `S7.i3_colMap` (`colMap = [1, 0, 1]`); general: `AtomLog.expand_getElem` |
| I4: a repeated raw column | Done | `S7.tI4`: raw `[y.0, x.0]`, one canonical column, witness `[1, 1]`; `S7.tZ` (Z1 as a term) `[0, 0]`; general: `AtomLog.expand_repeat` |
| I5: every `#logic_record` | Done, one change | `t6` covered: hand evidence loses `t6_rootRefs`, `t6_rootOK`; generated gains `Cleap.Tests.N.L.instLegalProbe`, `t6.legal`. No other record changed |
| I6: REPORT-C3b and K7 benchmarks | Done | No witnessed label lost. K7 rounds unchanged (one statement now names `b3.log.expand b3.map m`, which equals the model there: no alias). One refusal gained, none lost: see F4 |
| No statement of `Statement.lean` changed | Done | no diff |

### I2, the matrix after the switch

| Case | Before (I1) | After (I2) |
| --- | --- | --- |
| M1 | no witness; `g1` refused as a dead field | witnessed from index 3, `[0]` |
| M2 | no witness; `g1` refused as a dead field | witnessed from index 3, `[0]` |
| M3 | witnessed from index 4, `[0]` | the same |
| M4 | witnessed from index 3, `[0]` | the same |
| M5 | no witness; `g1` refused as a dead field | the same (`y.0` is a field of an unopened parent, X7) |
| M6 | witnessed from index 4, `[0, 0]` (raw `x.0` and the store's private column `y.0`) | witnessed from index 4, `[0]`: one canonical column, no clash |
| M7 | witnessed at index 5, `[0, 1, 0]` | the same |
| Z1 | no witness; `g2` refused | witnessed from index 4, `[0, 0]`: two raw columns read from one canonical column |

M1 and M2 post once, so their raw vector has one entry; the repetition the brief expects for a shared value shows in Z1 and I4, where both aliased fields are posted.

## 2. Design findings

**F1. X1: expansion sufficed.** The witness stays a vector over the raw columns. `AtomLog.expand` reads, for each raw column, the canonical model's entry at its representative, and appends the store's private columns. `expand_cert` proves `ModelCert` at the raw columns from `ModelCert` at the canonical ones, using only that each raw column is reachable (so `σ (canon x) = σ x`, `canon_value`). Carrying the map with the witness was not needed; `Certified` and its clients are untouched.

**F2. What S4 and S5 depended on beyond admission.** Alias-freedom was used in four places, all gone:
- `DInv.noAlias` and `NoAssume` (derivation from success, S4/S5): needed only so that `ScopeIn` stayed exact after an assumption. Reachability is monotone (`Reach.extends`), so the invariant carries without it.
- `LegalProbe.hA` and the `noAssume` theorems (legality, S5): the probe's soundness went through `canon_noAlias`; now `ScopeIn.pick` and `AtomRefs.refsOK` go through `InScope.reach`.
- `refute_sound`, `leafLabel_some`, `Branch.Holds.storeModel` now take `b.Valid S`. Before, coherence of the raw log sufficed; now the store is built on the canonized log, and reading it back needs the value law, which holds for reachable IDs only (REPORT-S6 F2). Every caller has validity at hand (`JPath.valid_end`, `Valid` of children), so no public statement moved.
- `searchB_root_iff` gained `Completes.Good u` (for `searchAt_wellScoped`): the canonized log's facts need a well-scoped map.

**F3. Cost.** Refusals: strictly fewer (`refsOK_of_scoped`). In the matrix M1, M2 and Z1 lose their dead-field refusal; nothing gains one. Witnessed labels: none lost; M6's witness is shorter (`[0]` for `[0, 0]`), because the private column for the aliased field is gone. Code: one module of lemmas (`Canonize.lean`). Generated legality: about 1% more generated proofs (the `unify_lg` continuations).

**F4. A refutation gained (I6).** In `Cleap/Tests/IntervalCloser.lean`, row B5 of `d5_open`: both atoms now lie on one canonical column, so the interval closer refutes the branch where before it saw two independent columns and left it open. The row reads `([], false, true, [], 3, 10, 2)`; `d5_open_none` keeps the old rows as data. This is the canonical store seeing a conflict the raw one could not, not a lost answer.

**F5. Files beyond the brief's list.** The generated legality walk lives in `Cleap/Meta/Connect.lean` (`legalCommand`, `instLegalShape`, `T.L.unify_lg`), so X6's "the generated walk emits it" needed edits there; only the legality part changed. Other modules changed only where they named `b.log.cols` in a store statement (now `b.clog.cols`): `SolverProgress`, `IndexedRounds`, `Schedule`, `StoreBuilt`, `Counters`, `LocalDiscovery`, `Prediction` and tests.

**F6. The canonical order.** `AtomLog.cols` is `nubID` of the references, which keeps the last occurrence; the canonical columns are the representatives in that order. A representative shared by an early and a late raw column moves, so the canonical order can differ from the raw one (I3). The expansion makes this invisible to clients; any future consumer of the canonical store directly must go through `colMap`.

**F7. What a pair field still needs.** Admission still asks the type code of numbers (`typeCodeOf S x = some .nat`), so a field of pair type is refused as a wrong type even when reachable. Admitting it needs admission by the field's type with P4's common model, and a store column per numeric leaf of the pair; X7's unopened one-constructor parent (a field step through the store) is the same joint step with products. Neither is in this step.

## 3. Proposals for `doc/DESIGN.md`

1. **D37**: state validity of references as reachability (`Reach []`) and admission as `reachB`; record the old raw-scope check as the alias-free special case (`refsOK_eq_scoped`).
2. **D36**: the store is built over the canonized log; the public model is the expansion to the raw columns (`expand`, `expand_cert`); the log stays raw (X3).
3. **Q27**: answered: a post through an alias is admitted, stored at the representative, and reported at each raw column.
4. **Legality (L19)**: add the bind-guard rule; remove A4's "no rule for `=:=`" and the alias-free invariant of the derivation.
5. Record F7 as the open item for pair fields, joint with products (P4).
