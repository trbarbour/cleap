# Report: step P1 (products: scoped conservation, pair typing, `e1p` and `e5` back to `source`)

17 December 2026 · brief: `doc/TASK-P1.md` · design: `doc/DESIGN.md` D28, D39, Q21, Q24 · review: `doc/REVIEW-97-104.md` §4 (Astra) · code: `KicsLean/ScopedRepair.lean`, `Cleap/Meta/Connect.lean` (the product table), `Cleap/Meta/Typing.lean`, `Cleap/Bridge/Capability.lean` (two rows) · tests: `Cleap/Tests/ScopedProducts.lean`, `Cleap/Tests/ScopedConservation.lean`, `Cleap/Bridge/PairTypingTests.lean`, `Cleap/Bridge/T6Joint.lean`, `Cleap/Bridge/CapabilityRecordTests.lean` · trace: `doc/TRACE.md` §46

**Status: complete through P1.4; P1.5 (optional) not reached.**

- PRs: P1.0 in PR 111, P1.1 and P1.2 in PR 114, P1.3 in PR 117, and P1.4 with this report in PR 119.
- `doc/REVIEW-107-116.md` (merged while P1.4 was in progress) asks in §4 for equality of the joint relation and rejection of the mutant with one shared valuation, and suggests a pair-valued result built from two numeric roots. `t6_joint`, `t6_joint_paired` and `t6M2_unpaired` do exactly this. Its §3 test of two independent importing modules for the product table is not done here; it is left for the first free-root client.
- Every theorem depends on at most `propext` and `Quot.sound`, and the axioms are pinned. The audit pins were re-pinned: there are more generated proofs.
- The frozen statements (`answers_iff_raw`, `wellTyped_success`, `Conserves.sem_repair`) are unchanged.
- The nine registered S2 queries all hold `source`. None holds `sourceRaw` for want of typing.

> **Products need scope, and with scope they conserve.**
>
> - A map that decides a field of a pair without deciding the pair can be met by a coherent raw valuation and by no well-typed one. That map is not scoped.
> - For typed, scoped terms, a repair from the roots down keeps every answer, in any context (`answers_iff_raw_scoped`, no `FlatCtx`).
> - That repair keeps equalities only at **live** IDs (Astra's correction): IDs reached through constructors that fit.
> - Matches on pairs are now typed, so `e1p` and `e5` are back to `source`.
> - `t6`'s joint relation over both unknowns is pinned as exactly `(1, 0)` and `(2, 1)`, and paired with a pair-valued source. A mutant with the same answers on `y` is told apart.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| X1 | Done, pinned. The map is `Compatible`, a coherent raw valuation satisfies it, and no coherent well-typed one does. It is not `BindsScoped`: a field is mentioned with no decision on its parent. The map is not `wellScoped` either | `x1_compat`, `x1_coh`, `x1_raw_sat`, `x1_no_typed`, `x1_not_scoped`, `x1_not_wellScoped` (`ScopedProducts.lean`); `x1_repaired_unsat` (`ScopedConservation.lean`) |
| X2 | Done, for every context: the repair is coherent by construction and well-typed | `TypeCode.repairT`, `repairT` (by `Valuation.ofRoots`), `coherent_repairT`, `wellTypedValuation_repairT`, `wellTyped_ofRootsT` (`wellTyped_ofRoots` without `FlatCtx`) |
| X3 | Done, at live IDs: the repair fixes well-typed valuations, keeps constructor tests, and keeps aliases between IDs of one type code | `Live`, `LiveScope`, `InScope.live`, `repairT_live`, `repairT_fix`, `ctorIs_repairT`, `alias_repairT`; why liveness is needed: `live_equal`, `live_lost`, `live_dead`, `live_lost_repairT` |
| X4 | Done. A coherent success of a typed, scoped term has a coherent well-typed success for the same value at the same fuel, and `answers ↔ answersRaw` follows with no `FlatCtx` | `satB_repairT`, `choose_repairT`, `gate_repairT`, `N.L.sem_repairT`, `Bool.L.sem_repairT`, `ConservesScoped` (+ `Transport.conservesScoped`), `TypedScoped`, `wellTyped_success_scoped`, `answers_iff_raw_scoped`; the program `second` over a non-flat context (`second_iff_raw`, `second_answers7`) |
| X5 | Done, as a paragraph: why the flat theorem is not the special case | `KicsLean/ScopedRepair.lean` module doc |
| X6 | Done: `e1p.typed` and `e5.typed` are generated, and their `source` rows are registered through B1's record, with `q.typed` as evidence | `#logic_typing e1p`, `#logic_typing e5` (`Capability.lean`); `#logic_record e1p`, `#logic_record e5` (`PairTypingTests.lean`) |
| X7 | Done: `t6`'s joint relation over `x` and `y` is exactly `(1, 0)` and `(2, 1)`, and it is paired with the pair-valued source | `JointOn`, `t6_semA`, `t6_joint`, `t6pS`, `t6p_obs`, `t6_joint_paired` (`T6Joint.lean`) |
| C1 | Done: a scoped, typed witness exists; an ill-typed raw witness, once repaired, keeps the bindings and the arbitrary value (5) of the shared field | `c1_scoped`, `c1_sat`, `c1_wellTyped`, `c1_raw_not_typed`, `c1_repaired` |
| C2 | Pinned. With `p` opened as a pair, the list is unsatisfiable by any coherent valuation and not scoped. With consistent fields it is not scoped, yet a well-typed witness exists (F2) | `c2_unsat`, `c2_not_scoped`, `c2c_not_scoped`, `c2c_sat`, `c2c_wellTyped` |
| C3 | Done: the answer survives a malformed, unread pair root, and the repair keeps it | `c3_raw_sat`, `c3_not_typed`, `c3_typed_sat`, `c3_wellTyped`, `c3_repaired` |
| C4 | Done: both queries report "typed; conserving", and the old refusal messages are gone | `Capability.lean` pins |
| C5 | Done: `t6M2` (`x + y = 2`, `y ≤ 1`) has the same answers on `y` as `t6`, the joint relation `(2, 0)` and `(1, 1)`, and is not paired with `t6`'s pair-valued source | `t6M2_answers`, `t6M2_joint`, `t6M2_joint_ne`, `t6M2_unpaired` |
| C6 | Unchanged: R2's `separates` and the cross-type alias counterexample still pass as pinned | `KicsLean/ProductQueries.lean`, not edited |
| C7 (P1.5) | Not reached. A free pair root is typed (`firstFree`) but not conserving: no scope evidence is generated (F7) | `PairTypingTests.lean` |
| Registry | Nine `source`, no `sourceRaw` for want of typing | `Capability.lean` |

## 2. Design findings

**F1. The scope premise (S1) is G10's, unchanged; liveness is derived from it.**

- The premise is `Agrees.Scoped` at the empty scope: `N.L.Scoped []` and `Bool.L.Scoped []`, with `BindsScoped` for guards, as G10 already states them.
- A scope is a list of (ID, arity) decisions taken on the path. The repair needs one more fact about it, that its decisions hold under `σ` and fit the context (`LiveScope`). That fact is not a premise: it holds at the empty scope and is kept by every branch taken (`LiveScope.choose`) and every binding that holds (`satB_repairT`).
- Every ID in a live scope is live (`InScope.live`). So the term's premise stays G10's scope, and liveness lives only in the proof.

**F2. Scope is sufficient, not necessary (C2).**

- C2 with consistent fields has a well-typed witness, though its list mentions `q`'s field under no decision on `q`. Scope does not travel through an alias: `p` is decided, `p` is aliased to `q`, and `q.0` is still out of scope.
- A weaker premise could let scope follow an alias to an opened ID.
- Recommendation: don't weaken it now. Generated programs decide a parent before its fields (narrowing), so the stricter premise costs nothing there.

**F3. Scope stays a separate predicate beside `Typed` (S1: "say which").**

- `Typed` is fixed per context and has no scope. Scope grows along a path.
- Joining the two would change `TermTyping.Typed`, which is a frozen statement, and every generated typing lemma.
- The two are bundled only where conservation needs both (`TypedScoped`).
- Generated queries have scope through goodness: `Completes.good_scoped` turns `q.good` into `Agrees.Scoped`. So a query with generated goodness and typing could get the scoped conservation with no new generator work. Products have no goodness today (F7).

**F4. S5: the single invariant is not worth its refactor now.**

- The proof needs scope and typing together at one point only: the premise of `ConservesScoped`.
- Search already keeps them apart, each with its own lemmas: `Compatible` through Z7, `WellScoped` through G9.
- Recommendation: keep the `TypedScoped` bundle, and refactor if a second consumer appears (capsules, which wait for X4, may be one).

**F5. Liveness is the right premise for sums (S7, Q21).**

- `repairT_live` uses the parent's actual constructor at each step: `CtorOK S p (σ p).index`, and the key lemma `TypeCode.repairT_app` is per constructor.
- With constructor-dependent field types, a field's type code would depend on the parent's constructor, so `typeCodeOf` would depend on `σ`. Today it does not (Y2).
- Live IDs fix that constructor. So the repair and X3 carry over if `typeCodeOf` is replaced by a live-ID typing that reads `σ`'s constructor. The flat repair could not do that.
- Recommendation for Q21: type fields at live IDs.

**F6. Not a corollary of R2.**

- No theorem of R2 becomes a corollary. R2's sort-safety of `Pair.L` is about the probe, and `Pair.L` has no `TermTyping`, so `ConservesScoped` has no instance for it.
- The pair-valued pairing works on the joint relation over IDs (`JointOn`), not through a `Pair.L` semantics.

**F7. Products as free roots are typed, not yet conserving.**

- `firstFree` (a free pair, its first field) is typed: the table's `Prod.L.hole_TY`.
- Its context is not flat, so the flat conservation is not emitted.
- The scoped one needs scope evidence, and `Prod.L` has no goodness because it is not connected.
- That is P1.5 (C7). It needs `Prod` connected, or a generated scope proof.

**F8. Pair typing lives with the lifted `Prod`.**

- `Prod.L` is lifted by `deriving Lifted` in each user module that needs it, and two such modules cannot be imported together.
- So the typing table is fixed text, elaborated right after `Prod` is lifted (`ensureProdTable`). An earlier attempt elaborated the table on demand, which duplicated it across modules.
- `Prod.L` gets no `TermTyping`, so a pair is typed only as a scrutinee or an argument (Q24 unchanged for results).
- Match sites on different scrutinee types in one group (`e1p`: a pair match hands its fields to a bit match) are proved one unit at a time, callees first.

**F9. The capability-record fixtures needed the generator off.**

- O2 and E1 (step B1) use `e5`'s shape precisely because the generator declined pair scrutinees. It no longer does.
- The new option `cleap.typing` (default on) lets `e5o` and `e5c` keep their hand-written `q.typed`.
- The D39 refusal pin moved from `e5` to a query with the generator off (`e5r`).

**F10. Atoms still lack a typing lemma.**

- `t6`, `twoGuards` and `gq` are not typed by the generator: `cleap_typed` has no `linAtom_typed` lemma.
- `gq`'s typing is hand-written (step B1). Nothing in P1 needs the others typed: X7 is about the reference term.
- Proposal: add `linAtom_typed` to the walker's lemmas.

**F11. K2's `(k, x)` regression stays on search rows.**

- `SumToOpen.kxT` returns a pair, and `Prod.L` has no semantics, so a pairing theorem about it would need `Prod` connected (P1.5).
- The joint form used for `t6` (`JointOn`, over the IDs of one valuation) applies to `kx` without connecting anything: `k`'s branch site and `x`'s root.
- Proposal: state `kx`'s joint relation that way in a later step.

## 3. Proposals for `doc/DESIGN.md` (not edited)

1. **D28/S1**:
   - record that the conservation premise is G10's scope at the empty scope, beside `Typed`;
   - record that the repair's invariant is the live scope (F1, F3).
2. **Q21**: type the fields of a sum at live IDs (F5).
3. **Q24**: pairs are typed as scrutinees and arguments through the product table. Products as results or free roots wait for `Prod` to be connected (F7, F8).
4. **D39**: a query may opt out of generated typing (`cleap.typing`) only to carry a hand-written `q.typed`. The record lists whichever is used (F9).
5. **L-list**: add `linAtom_typed` to the typing walker (F10).
