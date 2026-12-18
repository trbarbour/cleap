# Report: step P4 (prototype of a pair result: one step of simulation, and a common model)

18 December 2026 · brief: `doc/TASK-P4.md` · design: `doc/DESIGN.md` D28, D41, D42, L14, L17, L24, Q24 · review: `doc/REVIEW-B3-K3-P3-S5.md` §P3 (F6) · code: `Cleap/Std/ProdStep.lean` (new), `Cleap/Std/ProdModel.lean` (new) · tests: `Cleap/Tests/ProdP4.lean` (new), `Cleap/Bridge/ProdDiamond.lean` (count filter) · trace: `doc/TRACE.md` §65

**Status: complete, P4.0 to P4.3.**

- No runtime class is changed, and no instance of one is added for `Prod.L`: the pair's obligations are theorems beside the classes (Q7).
- Every new theorem depends on at most `propext` and `Quot.sound`; the equations of B2 on none. Axioms are pinned. The generated-declaration audit is unchanged (no generator was touched).
- One edit outside the new files: `Cleap/Bridge/ProdDiamond.lean` (P2's H2) counts the constants under `Prod.L` and pins that they all come from the owner. Proofs about the probe make Lean realize its equation lemmas (`Prod.L.probe.eq_1`, …) in the first module that unfolds it, here `ProdStep`. Those add no declaration of the lift, so the count now leaves out names ending in `eq_*` (`realizedEqn`). The pin is unchanged: the owner alone, 171 constants.

> **A pair's `simulate` needs no typing; its `has_instance` can't do without it.**
>
> - **One step (B3)** follows Q1's plan exactly, at one map, with no union of maps. It needs the fields' per-node lemmas at every scope (`KicsLean.ScopedComplete`) and one more lemma per field type that no class states: a hole whose term under the valuation decodes probes to a value (`HoleComplete`). It needs no type context: the given valuation's success already fixes every shape the step reads.
> - **The common model (B4)** is specified, not searched for: `smodel Γ D`, step R2's well-typed model. The stronger field lemma Q2 asks for already exists as `TermTyping.sem_value`: a typed value has a value under every well-typed valuation. B4 needs a context, a compatible map and a typed term, and no goodness.
> - **Q4: a typed variant of the obligation**, not a stronger goodness. A term whose fields are typed, at two roots, a number `x` and a pair `p`, under the well-scoped map that aliases `x` to `p`, probes to the hazard of P4.0, a value with no instance. Goodness is a property of the term. It can't reject that map, and `Completes.has_instance` quantifies over every well-scoped map. Compatibility rejects it.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| B1 | Done. `no_common` (no ground term decodes as a number and a pair of numbers), `raw_probe` (the probe returns `raw` itself under the empty map, `rfl`), `raw_no_joint` (no valuation gives both fields an instance). `Prod.L` has no `Semantics` (P3 F8), so the nested pair's meaning is stated field by field (`raw_fields`) | `Cleap/Tests/ProdP4.lean` §P4.0 |
| B2 | Done, generic in the field types. `probe_mk` (the fields' probes left to right), the five outcomes of the left field (`probe_mk_value`, `_fail`, `_cut`, `_need`, `_assume`), `children_mk`, `children_mk_value`, `children_mk_left`. At number fields: `b2_need`, `b2_need_children`, `b2_assume`, `b2_right_need` | `Cleap/Std/ProdStep.lean`; `ProdP4.lean` §B2 |
| B3 | Done, generic. `simulate` (at a scope), `one_step` (at the root, the shape of `Completes.simulate`, the meaning unchanged in the child case). Cases: constructor (Q1's plan), choice and guard (as for `N.L`), pair hole (`hole_value`). At number fields: `b3_N`, and a run along a valuation (`twoCoins_step`, `twoCoins_second`: after the left coin's child the right coin asks at the same map) | `ProdStep.lean`; `ProdP4.lean` §B3 |
| E3 | Done. `e3_no_instance` (no total instance), `e3_probe` (the left field gives `zero`, the pair fails), `e3_first` (a consumer that selects the left field gets `zero`, from the probe and under every valuation) | `ProdP4.lean` §E3 |
| B4 | Done, generic over field types with `TermTyping`. `common_model`: `smodel Γ D` is coherent, satisfies the map, is well-typed and gives the value a joint instance; `common_model_mk`: both fields have an instance under it. Lemmas `probe_value`, `sem_value`, `decodePair_wellTyped`, and `probe_ok` (the probe keeps the map compatible, Z13's premise). At number fields: `b4_xy`; under a compatible map deciding `x` to `succ`, `b4_Dx` (the instance `(1, 0)`) | `Cleap/Std/ProdModel.lean`; `ProdP4.lean` §B4 |
| B5 | Done. Shaped default: `b5_shaped` (the fresh pair hole gets `(0, 0)` under `smodel`, both fields have an instance under one valuation), `b5_untyped_fails` (under `DecisionMap.model` the pair hole fails: Q3). Sharing: `b5_diagonal` (every joint instance of `(x, x)` is on the diagonal, under every valuation), `b5_shared` (`(0, 0)` under `smodel`, and B4) | `ProdP4.lean` §B5 |
| B6 | Done. `apart_never_value`: under no well-scoped map does the probe of P3's `apart` give a value (both guards `ok` would make the map's model give `x` two constructors), so B4's premise fails; `apart_no_step`: B3's premise never holds, in either order of exposure | `ProdP4.lean` §B6 |
| E1 | Done. `e1_untyped`: under no context are both fields of `raw` typed; `e1_num`, `e1_pair`: the root a number rejects the pair field, the root a pair the number field. Through an alias: `e1_alias_typed`, `e1_alias_ws`, `e1_alias_probe`, `e1_alias_no_joint`, `e1_alias_incompatible` (F3) | `ProdP4.lean` §E1 |
| E2 | Done. `e2`: the map deciding the number root with the pair constructor is well-scoped, a coherent valuation satisfies it, the number hole has no value under it, the map is not compatible (B4's premise fails there), and the probe of the pair fails | `ProdP4.lean` §E2 |
| E4 | Done. P3's `apart_fields`, `apart_no_pair`, `together_joint` restated unchanged | `ProdP4.lean` §E4 |
| No instance for `Prod.L` | Done: `Normalize` is the generated one; no `Semantics`, `Agrees`, `Completes`, `TermTyping` or `ScopedComplete` instance is added | the three files |
| Checks | `lake build --wfail`, `lake test`, `check-forbidden`, `check-classical` (the three new modules listed), `check-compat`, `check-source-deps`, `test-checks` pass | CI |

## 2. Design findings

**F1. The hazard is step R1's counterexample, met again on the owner's lift.** `raw` probes to itself under the empty map. No valuation, coherent or not, gives both of its fields an instance. This is X1 to X3 of step R1 (`KicsLean/SortCounterexample.lean`) with the alias already made: there a well-scoped map aliased a number root to a pair root. Step R2 answered it for the reference `Pair.L` with sort-compatible states (`KicsLean/SortedSearch.lean`, Z11 to Z13). P4 carries that answer to `Prod.L`. Nothing in R2 had to change.

**F2. The exact hypotheses of B3.** `one_step` assumes:

- a well-scoped map `D`, a coherent `σ` with `σ ⊨ D`, and a joint meaning `ProdJoint.sem σ t = .value p`;
- `Good [] t`: fields good at the scope by their own `ScopedComplete.Good`; choices and guards as for `N.L` (`GuardOK`); a pair hole in scope;
- `ScopedComplete` for each field type, used for `simulate` at a scope that grows under choices;
- `HoleComplete` for each field type, used only in the pair-hole case.

It assumes no context, no compatibility, no typing and no stability lemma (Q5). The child case keeps `σ` and the meaning, which reads `σ` only. Two things are not available at `Completes`:

1. `Completes.Good` is fixed at scope `[]`. A pair under a choice needs its fields good at the extended scope, as in the reference `Pair.L` (`ScopedComplete`, step R2).
2. Deciding a pair hole `i` makes the probe read the field holes `i.child 0` and `i.child 1` through the field type's probe. Those holes are in no scope the caller has, so no goodness of the fields covers them. What the step needs is that such a hole resolves to a value when `σ` decodes it: W2 at an arbitrary ID. `N.L` has it (`N.L.resolve_complete`, `holeComplete_N`), and `Bool.L` by cases (`holeComplete_Bool`), but no class states it.

**F3. The exact hypotheses of B4, and why goodness can't replace them (Q4).** `common_model` assumes `D.WellScoped`, `Compatible Γ D`, `Prod.L.TY Γ t` (the owner's table), and `TermTyping` for each field type. It uses no goodness and no scope. A term-level goodness can't do the work, whatever its strength:

- `xp = (hole x, hole p)`, with `x` a number root and `p` a pair root, has both fields typed by their tables (`e1_alias_typed`). Goodness accepts it: both holes are roots, so they are in scope at every scope (`Prod.L.SW`, `Good`).
- The map `[(x, alias p)]` is well-scoped (`wellScoped_sound`). The probe gives `(hole p, hole p)`, the hazard (`e1_alias_probe`). No valuation gives it an instance (`e1_alias_no_joint`).
- `Completes.has_instance` quantifies over every well-scoped map, so it is false for this good term. Only a premise about the map rejects the map, and `Compatible Γ` does (`e1_alias_incompatible`).

So the obligation needs a typed variant: a context, a compatible map and a typed term. Its conclusion uses the specified model `smodel Γ D`. This is R2's `wellTyped_has_instance` (Z12) with `ProdJoint.sem` for the meaning. A goodness that mentions maps would be typing under another name. B4 is not just easier with the typed variant: without it the statement is false. B3 is not easier with it either: it uses neither the context nor compatibility.

**F4. Q2's stronger field lemma exists already.** For a field type with `TermTyping`, `sem_value` gives a typed value a value under **every** well-typed valuation, so under any specified completion of the map. The common model is therefore built in one stroke rather than from two existence proofs: `smodel Γ D`, the map's decisions completed by the witness of each undecided class's type code. Under it the fields are instances at once (`common_model_mk`). No field lemma about "a completion compatible with the root types" had to be invented. The completion is `smodel`, and its well-typedness is `smodel_spec`.

**F5. Defaults and sharing (Q3).** `DecisionMap.model` gives a fresh pair hole `app 0 []`, which isn't a pair (`b5_untyped_fails`). `smodel` gives it `(0, 0)` (`b5_shaped`). A repeated scalar hole keeps its sharing with no extra work. The meaning of `(x, x)` reads one root, so every joint instance under every valuation is on the diagonal (`b5_diagonal`). `smodel` reads one canonical class per ID, so it gives `(0, 0)`. The scalar proofs' use of `D.model` is sound only because constructor 0 of `N.L` and `Bool.L` is nullary. That is the coincidence the reference `KicsLean/Products.lean` already records.

**F6. Scalars don't need the typed variant, and it costs them nothing (the report's question).**

- For `N.L` and `Bool.L` the untyped `has_instance` holds for every well-scoped map. An incompatible decision on a number hole makes the probe fail rather than return a bad value (`e2`: the pair's probe fails at its number field). Their default decodes.
- They already have `TermTyping`, so the typed statement holds for them too (Z12). There `smodel` and `D.model` agree on undecided classes typed `nat` or `bool`.
- The typed variant would serve scalars better in only one way: one interface for every type, so that a pair of scalars composes with no case split on the field type.

So the proposal (§3) keeps the untyped class for scalars and adds the typed one, rather than replacing it.

**F7. Stability (Q5): none used.** B3 never extends a map except to a child that `σ` satisfies, and it proves only that `σ` still satisfies the child. B4 is stated at the map the probe reads. E2 pins the hazard Q5 names: a binary constructor on a number root is satisfied by a coherent valuation and defeats number decoding. Compatibility excludes it, and the probe already fails at it.

**F8. Order of exposure (Q6) and partial pairs (E3).**

- Nothing here swaps evaluation order. B3 simulates left then right, as the generated probe does (`probe_mk`).
- `(zero, failed)` has no total instance, and its probe fails after the left field gave `zero`. A consumer that selects the left field gets `zero`, because the right field is never demanded. This matches P3's source observation (`fstZeroFailed_obs`).

**F9. Nested pairs can't yet be stated generically.** B4 is generic over field types with `TermTyping`. `Prod.L` has none (Q7, and this brief forbids adding one), so a field that is itself a pair (B1, B5) is handled at its one shape, with its meaning written field by field. Composition is the generator's task (F10). It is also why `searchAt_compatible` (Z13) can't yet be applied to a pair program: it takes the `TermTyping` instance. `probe_ok` is its premise, proved.

**F10. What the generator would have to emit for a product owner,** to turn these theorems into the classes' obligations. None of this is done here.

- `Semantics (Prod.L α β) (α' × β')` from `ProdJoint.sem` and `decodePair`.
- `TermTyping` from the owner's `Prod.L.TY`, with `ValTY`, `probe_ok`, `probe_value`, `sem_value` and `decodePair_wellTyped`. All five are proved here, generic in the fields. Nested pairs then compose, as the reference `Pair.L` does.
- `ScopedComplete` from `Good` and `simulate` here, plus `agree`, `children_ws` and `model_instance`. The last one, untyped, is false for pair holes (F3), so it should become typed.
- `HoleComplete` for each scalar type, proved once in the runtime. It is a lemma, not generated code.

An alternative to generating all of this is to connect `Prod.L` to the reference `Pair.L` by a reference isomorphism (`KicsLean/Transport.lean`) and transport R2's instances, as the connected scalar types do. Whether a type with parameters can be connected that way is not tested here (D42).

**F11. A detail of the generated probe.** `Prod.L.resolve` reads the field holes at `i.child t`, the children of the ID it was given, not of its canonical ID. So does `N.L.resolve`. The typing lemmas use this (`typeCodeOf_field0`, no canonical ID needed). The value of an undecided pair hole is the canonical hole, as for every type.

**F12. A Lean detail, for later briefs.** The elaborator does not reduce a probe under a nonempty map by `rfl` (the `List.lookup` on IDs gets stuck), though the kernel does. Tests that read such a probe use `decide +kernel` on a Boolean summary (`twoCoins_second`). Under the empty map `rfl` works.

## 3. Proposals for `doc/DESIGN.md`

1. **Q24, the interface for a pair result (Q4 answered).**
   - Split the two obligations of `Completes` by what they need. `simulate` stays untyped, at a scope (`ScopedComplete`), with `HoleComplete` added for field types.
   - `has_instance` takes the typed form: for a context `Γ`, a compatible well-scoped map and a typed term, the value has an instance under `smodel Γ D`.
   - Root types come from the context the generator emits (D39). Compatible decisions come from `Compatible Γ`, which the search preserves (Z13, `probe_ok`).
   - Record that the untyped form is false for a good, typed pair term (F3), and that scalars keep it as a corollary.
2. **D41, the joint relation.** Add to the record of the hazard the alias form of F3. A typed program meets the hazard only through an incompatible map, which a compatible search never builds (Z13).
3. **L24 (cost of the obligations).** One step of a pair is linear in its fields' steps, with no map union (B3). The common model is one `smodel` (B4).
4. **D42.** Before generating the instances of F10, decide between generating them in the owner and transporting the reference `Pair.L`'s instances through a reference isomorphism. The first is a template per owner. The second needs connection for parametrised types.
5. **Q7 (`LawfulAlts`).** Unchanged: open for pairs together with the instances.
