# Report: step S4 (from a source answer to a run: the premises discharged, then Q26 for `t6`)

18 December 2026 · brief: `doc/TASK-S4.md` · design: `doc/DESIGN.md` D36, D39, D40, Q20, Q26 · code: `KicsLean/StoreBuilt.lean`, `KicsLean/AltBound.lean`, `KicsLean/Derive.lean` (new), `Cleap/Meta/Alts.lean`, `Cleap/Meta/Connect.lean` (`connectAlts`), `Cleap/PreludeAlts.lean`, `Cleap/PreludeTyping.lean` · tests: `Cleap/Tests/StoreBuilt.lean`, `Cleap/Tests/AltBound.lean`, `Cleap/Tests/RunGenerated.lean`, `Cleap/Tests/Derive.lean`, `Cleap/Tests/EmptyLog.lean`, `Cleap/Bridge/GeneratedEvidenceTests.lean`, `Cleap/Bridge/T6Run.lean` · trace: `doc/TRACE.md` §53 · PRs: 127 (A1–A4), this one (Q1–Q4)

**Status: complete, A1 to Q4, with one premise added to E8 and E9 (F1) and two expectations of the brief corrected by evidence (F5, F7).**

- Every new theorem depends on at most `propext` and `Quot.sound`; the axioms are pinned. New modules are on the migration list of `scripts/check-classical.sh`. Audit pins moved with the generator in PR 127 (the alternatives walk adds declarations); none moved in this PR.
- No fixed statement changed. `exists_holding` is gone from `RunGenerated.lean`: `z7_run` uses the hand valuation `σ7` (T9).

> **Q26 holds for `t6`, from the source.** For each observation `(a, b)` of `t6`'s pair-valued source (`(1, 0)` and `(2, 1)`), there are a valuation decoding `x` to `a` and a stage from which every round of the reference schedule has a witnessed candidate whose branch holds under it and whose value has `b` as an instance. The only hypothesis is the observation (`t6_q26`). The chain is: the source pairing gives the valuation; success under it gives a finite joint derivation (E9); the derivation gives the run (E4 and T11). No search is used to obtain anything.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| E1 | Done | `holds_store_model`; `run_witnessed_noModel`, `run_stream_noModel` (`KicsLean/StoreBuilt.lean`) |
| E2 | Done | `itr_nat` and the closure lemmas of the interned set |
| E3 | Done. No acyclicity needed (F4) | `Linear.exactStore_of_valid` |
| E4 | Done | `run_witnessed_valid`, `run_stream_valid`, `run_stream_stop_valid` |
| E5 | Done | `AltShape`, `LawfulAlts`, `bbranching_of_aw`, `bbranching_all` (`KicsLean/AltBound.lean`) |
| E6 | Done | `z7_run` (no hypothesis), `z7_run_valid`; `z7.bbranching` generated |
| E7 | Done | `T.L.instLawfulBProbe` emitted by `connectAlts`; `linAtom_typed'` in the typing walk; `gq`, `t6`, `twoGuards`, `z7` typed by the generator (`GeneratedEvidenceTests.lean`) |
| E8 | Done, **with a fourth premise** (F1). Key consistency proved for `t6` and the mixed query `e12` by evaluation of a syntactic sufficient form on the generated term at fuel 0, not generated (F2) | `no_refusal` (`KicsLean/Derive.lean`); `KeysOK`, `N.L.keyCons_of_guards`, `N.L.rootRefs_of_guards`; `t6_keysOK`, `t6_rootOK`, `e12_keysOK`, `e12_rootOK` |
| E9 | Done, with the same premise | `derivation_of_semA` |
| E10 | Done for both pairs | `t6_derivation`, `t6_q26`, `t6_q26_10`, `t6_q26_21` (`Cleap/Bridge/T6Run.lean`) |
| E11 | Done | `t6_q26_stop`, from `run_stream_stop_any` |
| E12 | Done. Plain answer through T11 with its derivation by evaluation; the constrained one through E9 | `run_witnessed_empty`, `run_witnessed_any`; `e12_plain`, `e12_constrained`, `e12_stages` (`Cleap/Tests/EmptyLog.lean`) |
| E13 | Done, for every stream entry, empty log included | `searchIStages_cert`, `witnessed_empty_model`; `t6_streamCert`, `e12_cert` |
| K1 | Done. 85 admissible maps, 932 cases, all `exactOK` | `Cleap/Tests/StoreBuilt.lean` |
| K2 | Done. Store built; the branch is unresolved, never refused | `k2_store`, `k2_unresolved` |
| K3 | Done | `k3_none`, `k3_refused` (`wrongType`) |
| K4 | **Corrected** (F5). No generated query has three alternatives at one choice. Generated `tri` gets bound 2; a hand-built ternary choice has bound 3 and not 2 | `tri_root_kids`, `ter_bbranching`, `ter_not_two` (`Cleap/Tests/AltBound.lean`) |
| K5 | Done. One candidate from stage 2, witnessed `[1, 0, 0]` from stage 8; the mutant `t6M2` never covers `(1, 0)`, at any stage | `t6_stages`, `t6M2_not_covered` |
| K6 | Done. `[1, 0, 0]` certifies `(1, 0)`; the same store admits `(2, 1)`; `(2, 0)` rejected | `t6_cert` |
| K7 | Done, **with a closer** (F7). Plain answer witnessed from stage 1 at any closer; exhaustive from stage 2 with a two-atom closer, never with none | `k7_plain`, `k7_stages`, `k7_stages_noCloser` |
| K8 | Done | `k8_keyCons`, `k8_rootRefs`, `k8_derivation`, `k8_search` (`Cleap/Tests/Derive.lean`) |
| K9 | Done. Good, typed, root references hold, `semA` is `value 0` at every valuation, the search has no candidate and one `clash`; key consistency alone fails | `k9_good`, `k9_typed`, `k9_rootRefs`, `k9_semA`, `k9_search`, `k9_not_keyCons` |

## 2. Design findings

**F1. E8 and E9 are false as the brief states them (Q26, T8).** Goodness and typing say nothing about the references of an atom: `Constraint.Scoped` and `ConstraintOK` of `.atom` are `True`. So a good, typed, key-consistent term can be refused on a holding path in three ways:
- an atom on a Bool-typed root (`wrongType`);
- an atom on a field `x.0` (`deadField`);
- an alias `x ↦ y` followed by an atom on `x.0` (`deadField`: `refsOK` tests the raw reference, not its canonical form).

The fix, on Fable's guidance and pending Tim's decision: a fourth premise **`RootRefs S σ t`**, every atom posted on the σ-path refers only to roots of number type (`LinAtom.rootOK`). It implies `refsOK` at any map (`LinAtom.rootOK_refsOK`).
- **Proposal (D39, Q26):** make goodness or typing carry the atom-reference condition, so the generator discharges it with the rest. The lifter already emits atoms only over root holes of number type.
- **The next fragment needs more.** A field atom (`x.0 ≤ 2` after `x =:= succ y`) is refused today, though its meaning is fine. Allowing it means testing `refsOK` on the canonical form, or interning fields as columns. This blocks recursion over data with atoms on fields.

**F2. Key consistency: its form, and who proves it (T8).**
- **Form.** Per σ-path, not per term: `KeyCons σ t`, a key posted on the path of `σ` carries one payload. A per-term form ("distinct keys at distinct guard sites") is false for generated code. `linAtom` lifts a choice out of its operands (pull-tab), so sibling alternatives post under one key with different payloads; they never meet on one path.
- **Sufficient syntactic form.** `KeysOK (N.L.guards t)`: over every atom guard at every alternative, a reused key carries one payload. It is decidable on a concrete term. It implies `KeyCons` at every valuation (`N.L.keyCons_of_guards`), and the same walk gives `RootRefs` (`N.L.rootRefs_of_guards`).
- **Who proves it.** Here, evaluation of `KeysOK` on the generated term at one fuel (`decide +kernel`). That suffices for `t6` and `e12`, whose meaning does not depend on fuel. It is not generated.
- **Can the generator emit it?** Yes for keys, by the walk that emits goodness: the lifter takes each guard key from the supply at a fresh site. Pull-tab sharing is the one case where a key repeats, and there the payloads differ only across alternatives. **Proposal:** emit `KeyCons` as a per-path lemma by the walk, with a pull-tab rule: under `choice`, the alternatives are separate paths.
- **Should `Good` carry it?** Not in its current form. `Good` is per term, and the per-term form is false (pull-tab). A path-indexed premise is the right shape for E9; the generator can emit it beside `Good`.

**F3. The measure that ends the path (T8).** Each step of the derivation adds a decision to the map or an entry to the log. Both stay within finite universes:
- decisions below the roots of `t`, to the depth of `σ`'s tree at each root (`univ σ F R`, `map_length_le`);
- posts on the σ-path (`posts σ t`).

So `(univ length + posts length) − (map length + log length)` falls by at least 1 at each step (`derive_aux`). The measure is general for terms whose demands stay below their roots (`DemandBound`: `posts`, `roots`, `posts_mem`, `need_root`, `assume_spec`). The class has an instance for the reference `N.L` and a transport to lifted types (`DemandBound.ofRef`).
- **Special to this fragment:** `roots` is finite because the term has finitely many choices at the fuel used. For a recursion, each fuel has finitely many, so the measure is per fuel; that is enough, since a derivation is taken at one fuel. `Bool.L` has no instance; queries with a Boolean result need one.
- **Proposal:** emit `DemandBound` per lifted type, as `LawfulBProbe` is emitted now. `instDemandBound` is written twice by hand (`T6Run`, `EmptyLog`).

**F4. E3 needed nothing of `WellScoped` beyond scope (D36).** `exactStore_of_valid` uses compatibility and that keys and alias targets are scoped. No acyclicity: alias cycles are admitted (K1 includes them). The proof goes through a pigeonhole on chains: a chain longer than the map revisits an ID.

**F5. The generator never emits more than two alternatives (Q20, K4).** `<|>` lifts to `choice2`, and narrowing of `N` and `Bool` has two constructors. So the generated bound is always 2, and K4's "generated bound 3" cannot occur. The generic lemma (E5) is checked at 3 on a hand-built term (`ter_bbranching`, `ter_not_two`).
- **Callees with a supplied bound.** The walk proves `u.G.aw` and `u.L.aw` per unit, callees first, and reuses them at call sites. A callee with a supplied bound would enter the same way, by its lemma. Tier-2 rigid calls have no alternatives lemmas yet, so a query that calls one is not bounded by the walk (`#logic_alts` reports it).

**F6. What E10 needed that a general theorem for the atom fragment also needs (Q26).**
1. **A completeness of the pairing that yields a valuation** at the observation (here `t6_joint_paired`, from `t6_semA`). The generic route is `CmpF`; `t6`'s pairing is stated on the joint relation over both unknowns (P1.4).
2. **A fuel at which to derive.** `t6`'s meaning does not depend on fuel, so fuel 0 serves. In general the pairing gives some fuel `n`, and the derivation is taken there. Then `KeysOK` must hold at `n`, so it must be generated, not evaluated (F2).
3. **The four premises of E9**: goodness and typing (generated), key consistency and root references (F1, F2).
4. **The branching bound at every fuel from `n`** (generated, F5).
5. **The log premise gone** (T11, `run_witnessed_any`).

Items 2 and 3 are what a general theorem lacks today.

**F7. A run is exhaustive past an unsatisfiable leaf only with a closer (K7, D40).** The box enumeration reports an empty interval as unknown, never closed (K2). So with no closer the leaf of `x + 1 = 0` stays an unresolved candidate, and no round in the table of stages 0 to 7 is exhaustive (`k7_stages_noCloser`). With a closer that tries two-atom combinations, the leaf closes, and in the table of stages 0 to 5 every round from stage 2 is exhaustive (`k7_stages`). The plain answer is covered from some stage either way (`k7_plain`). *As written at S4 both tables were finite; step K3 proved the claims for every stage (`doc/reports/REPORT-K3.md`): with no closer, no round is exhaustive (`k7_noCloser_never`), and with the interval closer every round from stage 2 is exhaustive with the plain answer as its one candidate (`k7_interval_covered`).*
- **Proposal (D40):** let the reference solver close an empty interval when the store has one variable. The certificate is the combination of the two bounds, which is what `pairCloser` finds.

**F8. One candidate covers both observations of `t6` (T10).** K5's single candidate holds under both `x = 1, y = 0` and `x = 2, y = 1`; its returned model `[1, 0, 0]` shows only the first (`t6_cert`). A client that read only the returned numbers would miss `(2, 1)`; one that read only `y` would accept the mutant's `(2, 0)`. E10 states coverage with the observed first coordinate explicit, as T10 asks.

**F9. The two-part public guarantee as a capability (Q26).** E10 and E13 together are the guarantee: every source answer is covered from some stage, and every shown model is certified. **Proposal:** register it as a capability once F1's premise is carried by `Good` or typing and `KeyCons` and `DemandBound` are generated. Then the record can state it per query with no hand evidence. Today it would need two hand lemmas per query (`KeysOK` by evaluation, the transport instance).

## 3. Proposals to `doc/DESIGN.md`

- **Q26:** the statement of E10 and E11, with the premises of F6; the empty log is covered by T11 (`run_witnessed_any`), so N3 to N5 lose their log premise.
- **D39:** emit `DemandBound` and a per-path `KeyCons` lemma; carry root references of atoms in goodness or typing (F1, F2, F3).
- **D40:** close a one-variable empty interval in the reference solver (F7).
- **D36:** E13 is the certificate for stream entries; the empty log needs no model. Capsules can start from `searchIStages_cert`.
- **Q20:** the generated bound is 2 for every current query; a supplied-bound entry for callees, and alternatives lemmas for tier-2 rigid calls (F5).
- **Next fragment (recursion, calls, checked conditionals):** generated `KeysOK` at every fuel, atoms on fields (F1), and `DemandBound` for `Bool.L`.
