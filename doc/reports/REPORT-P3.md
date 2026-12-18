# Report: step P3 (the product owner's order and bound tables; the observation of a pair result)

18 December 2026 · brief: `doc/TASK-P3.md` · design: `doc/DESIGN.md` D28, D41, D42, L14, L16, Q20, Q21, Q24 · review: `doc/REVIEW-V3-S4-P2.md` §3 · code: `Cleap/Std/Prod.lean` (order, bound), `Cleap/Std/ProdJoint.lean` (new), `Cleap/Source/PairObs.lean` (new), `KicsLean/BoolUnifyMono.lean` (new), `Cleap/Meta/Evidence.lean`, `Cleap/Meta/Alts.lean`, `Cleap/Meta/Connect.lean` (two lines) · tests: `Cleap/Bridge/PairIterates.lean` (new), `PairTypingTests.lean`, `ProdLegA.lean`, `ProdDiamond.lean` · trace: `doc/TRACE.md` §59

**Status: complete, P3.1 to P3.4.**

- Every new theorem depends on at most `propext` and `Quot.sound`; the owner's order and bound lemmas, and `KicsLean.Bool.L.unify_mono`, on none. Axioms are pinned and the audit counts re-pinned (the counts rise by the new generated proofs).
- `checkLiftOwner`, the scope rule and the statements of the scoped conservation theorem are unchanged.
- Two edits outside the brief's file list, both on Fable's ruling (F1 below): `KicsLean/BoolUnifyMono.lean` (new) and, in `Cleap/Meta/Connect.lean`, the Boolean reference's `unifyMono` field and its import. `Cleap/Meta/Evidence.lean`, in no brief's list, carries the monotonicity walk the brief asks to extend (F2).

> **A free pair root now iterates and is bounded, and a pair result has a written meaning.**
>
> - The owner has an approximation order and a bound on alternatives for `Prod.L`. The generator's monotonicity and bound walks accept a pair of connected types as a scrutinee, an argument or a continuation argument.
> - `firstFree` and `linkedFree` get `q.R` and `q.alts`. For `linkedFree`, exactness gives both bits as instances of its one answer, and the run theorem holds with every premise generated.
> - The meaning of a pair is the joint relation under one valuation. At the source, a shared unknown gives the diagonal, two unknowns give all four pairs, and `(zero, failed)` gives no total pair while `fst` of it gives `zero`. On hand-built products, the joint instance lemma holds, fields realisable only apart give no pair, and the exposure order changes no value.
> - Two gaps found on the way and closed: `=:=` on a Boolean-shaped type had no monotonicity lemma, so no `Bit` query with `=:=` had ever iterated; and the monotonicity walk assumed one scrutinee type per group of match sites.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| I1 | Done. `Prod.L.Approx` (fields by their own orders, `cut` least, pointwise on alternatives); `Approx.refl` from reflexive fields, `Approx.trans` from transitive fields (the runtime has no class for transitivity, so the field laws are arguments); `cut_le`, `mk_le`, `narrow_mono`; `instApproxOrder`, `instApproxRefl`, `instMonoTarget` | `Cleap/Std/Prod.lean` §Order |
| I2 | Done except `instLawfulAlts` (F3). `Prod.L.AW`, `AW.mono`, `instAltShape`, `mk_aw`, `hole_aw`, `narrow_aw_one` (one alternative, `1 ≤ A`) and the walker's `narrow_aw` (`2 ≤ A`) | `Cleap/Std/Prod.lean` §Alts |
| X1 | Done: `#logic_alts firstFree` and `linkedFree` report `bounded: q.alts` (bound 2) | `PairIterates.lean` |
| I3 | Done: `firstFree.R`, `linkedFree.R`, `q.alts`, `q.bbranching`, generated | `PairIterates.lean` |
| I4, X2 | Done. `#logic_outcomes linkedFree`: iterates, good, exact proved. `linkedFree_exact` (by `Capability.exact_of` at four rounds, exhaustive); the one answer is the second field's hole with the first aliased to it (`linkedFree_answers`); each bit is an answer (`linkedFree_instances`). `linkedFree_run`: `run_witnessed_any` with `linkedFree.R` and `linkedFree.bbranching`, the derivation by evaluation and validity from `linkedFree.good` and `linkedFree.typed`, the valuation by hand (as `z7`) | `PairIterates.lean` |
| X3 | Done. A leg proves `pairLe` and `pairAW` with the owner's tables at `Bit.L`; the join uses them, instantiates the order at `N.L`, and both legs' queries have generated monotonicity. Still one set of declarations: 171 constants under `Prod.L`, all from `Cleap.Std.Prod` (115 before the new tables) | `ProdLegA.lean`, `ProdDiamond.lean` |
| X4 | Done. A nested pair: each walk names the type (`e5n`). A pair-valued result (`pairOut`): the bound and the monotonicity walks refuse it, naming P3.4's specification as the missing semantics. The typing walk's message is P2's (in S5's file, unchanged) | `PairTypingTests.lean` |
| X5 | Unchanged: `Cleap/Tests/ScopedProducts.lean`, `ScopedConservation.lean` build as pinned, not edited | build |
| I5 | Done: `sharedFree_obs` (diagonal), `twoFree_obs` (four pairs), `zeroFailed_obs` (nothing total), `fstZeroFailed_obs` (`zero`) | `Cleap/Source/PairObs.lean` |
| I6 | Done: `apart_fields` (each field an instance, each under its own valuation), `apart_no_pair` (no valuation gives the pair) | `Cleap/Std/ProdJoint.lean` |
| I7 | Done: `joint_instance` (general), `together_joint` (the compatible product's joint instances), `semSndFirst_value` and `together_sndFirst` (same values with the second field first) | `ProdJoint.lean` |
| X6 | Done: `apart_no_pair_sndFirst` | `ProdJoint.lean` |
| Checks | `lake build --wfail`, `lake test`, `check-forbidden`, `check-classical` (new modules listed), `check-compat`, `check-source-deps`, `test-checks` pass | CI |

## 2. Design findings

**F1. `=:=` on a Boolean-shaped type was not monotone in the generator's eyes, so no `Bit` query with `=:=` ever iterated.** Material; Fable ruled.

- The reference table (`refShapes`, `Cleap/Meta/Connect.lean`) gave `N.L` its `=:=` monotonicity lemma and `Bool.L` none, so no `T.L.unify_mono` was generated for `Bit`. `linkedFree.L` had no evidence after its pair match site was proved, with a goal headed by `unify`.
- Fable chose to fix it here, with the lemma in a new module: `KicsLean.Bool.L.unify_mono` (`KicsLean/BoolUnifyMono.lean`, axiom-free, the statement of `KicsLean.unify_mono`), named in the Boolean reference's `unifyMono`. The S5 thread was told of the two-line overlap in `Connect.lean`.
- Regression without pairs: `bitLinked` (two free bits, linked) now iterates (`PairIterates.lean`).

**F2. The monotonicity walk assumed one scrutinee type per group of match sites.**

- A match on a pair whose field is matched again makes one group with two scrutinee types (`e1p.M1.G` on `Prod.L`, `e1p.M1.A2.G` on `Bit.L`). `evidenceGroup` stated every unit at the first unit's scrutinee, an ill-typed goal that failed. Before P3 this never showed, because the pair was refused first.
- `evidenceGroup` now proves such groups in batches of one type, callees first, as `altsGroup` already did. `e1p` and the diamond's legs now get monotonicity evidence.

**F3. `instLawfulAlts` for `Prod.L` cannot be stated under F8 (brief I2 against F8).**

- `LawfulAlts α` presupposes `Semantics`, `Agrees`, `Completes`, `TermTyping` and `BranchTerm` for `α` itself, which F8 leaves unbuilt for pairs. I followed F8: the pair has `AltShape` and the walker's lemmas, not `LawfulAlts`.
- Nothing needs it today: the run theorems ask `LawfulAlts` of the result type only (through `bbranching_of_aw`), and a pair is never a result (Q24). It belongs with the pair-result instances.

**F4. The order and bound tables fit one pattern a generator could emit for any single-constructor type (D42, Q21).** Evidence: the owner's tables beside `approxCommand` and `awCommand`.

- **Order:** one rule per constructor taking `ApproxOrder.le` of each field at the field's own type, plus the five fixed rules. Reflexivity needs `ApproxRefl` of the fields. Transitivity needs transitive field orders as arguments, since the runtime has no class for it. A class `ApproxTrans` would make it an instance.
- **Bound:** one rule per constructor taking `AltShape.AW A` of each field; narrowing has as many alternatives as constructors. For a product that is one, so `narrow_aw_one` needs `1 ≤ A`.
- **Continuation:** `narrow_mono` and `narrow_aw` are generic in the continuation's result, given `MonoTarget` or `AltShape` of that result.
- The only per-type inputs are the constructors with their field types, and the field instances found by instance search. That holds for any non-recursive single-constructor type with any field types, and for sums once field types may depend on the constructor (Q21). The walks' acceptance tests (`isOrderedPair`, `isBoundedPair`, `isGoodPair`, `isProdTable`) are four copies of one test and should become one table keyed by owner (D42).

**F5. Q20 holds as the brief states.** A match on a pair contributes one alternative (its narrowing) and the continuation its own, under one common `A`. The bound composes as a maximum: `firstFree` and `linkedFree` are bounded by 2, as scalar queries are.

**F6. What `Completes` for a product needs for simultaneous realisability, concretely (F5, F7).**

- The derived probe (`Prod.L.probe`) already exposes the fields left to right under one decision map. A `need` or `assume` from the first field stops the probe, and the search re-probes the whole pair under the extended map, so the second field is probed with the first field's decisions in force.
- An instance would need four things:
  1. `Semantics`: `ProdJoint.sem` with `decodePair`, which pairs both fields under one `σ`.
  2. `Agrees`: for a value probe `mk a b` under `D`, every `σ ⊨ D` gives `(u, v)` with `u` from `a` and `v` from `b`. `joint_instance` reduces this to the fields' `Agrees`.
  3. `Completes`: from `sem σ (mk a b) = value (u, v)`, a map `D` with `σ ⊨ D` whose probe reaches a value. Each field's `Completes` gives its own map, both satisfied by the same `σ`. The missing lemma is that a field's probe that reaches a value under `D₁` still reaches it under any extension `D₁ ∪ D₂` satisfied by `σ` (probe stability under extension, for the second field probed after the first). With it, the joint map is the union, because one `σ` satisfies both.
  4. `Good`/`SW` at the pair: exists since P2.
- `semSndFirst_value` shows the order of exposure is not part of the meaning. A probe that exposed the second field first would need the same stability lemma with the roles swapped.

**F7. The source semantics needs no notion of a partial pair (F6).** Approximate values already include `(zero, ⊥)`: `zeroFailed_partial` derives it. `Obs` keeps total values only, so a partial pair is a derivation, never an observation. Demand-sensitivity is already in the rules: a projection demands one field (`fst_of_pair`, `snd_of_pair` give a field's observations from the pair's, not back).

**F8. What a field atom on a pair would need.**

- **Scope:** narrowing the pair records `(i, 2)`, so `arg 0 i` and `arg 1 i` are in scope under it (P2's rule, enough for products).
- **Typing:** `typeCodeOf (arg k i)` is read from the product type code (`typeCodeOf_arg`), which `narrow_typed` already uses.
- **Store:** `RootRefs` (D41) admits atoms on roots only. A field atom needs the posting-branch premise S5.1 is generating (`refsOK` at the branch, for which a field reference is legal when its parent is decided), and `DemandBound` instances per field type (S5.3).
- **Walks:** `linAtom` lemmas take number holes, and a pair's field hole is one after narrowing, so no new walk lemma is needed. The joint step after S5 can be planned on these.

**F9. What `Bool` would need from an owner (D42).** `Bool` is connected by reference (`Bool.L`), so it has every table. An owner would only move the generated declarations into one module, as for `Prod`. Today every module that derives `Bit`-like types gets its own connection, and none clashes, because they are distinct types. Only a lift of a type defined outside Cleap (like `Prod`) needs an owner, so `Bool` needs none unless Lean's `Bool` itself is lifted.

## 3. Proposals for `doc/DESIGN.md`

1. **D42:** one table of owners and their tables (typing, scope, order, bound), read by every walk, in place of four per-walk tests (F4).
2. **Q24:** mark "a free pair root iterates and is bounded" done; keep the pair result open, with the four requirements of F6 as its plan, the probe-stability lemma first.
3. **L16:** add an `ApproxTrans` class, so that a generic type's order is transitive by instance (F4).
4. **D41:** record the meaning of a pair as stated in `Cleap.Source.PairObs` and `Cleap.Std.ProdJoint`: the joint relation under one valuation, with no partial pairs among observations (F7).
5. **Reference table:** a connected reference must provide every lemma the walks use. A check that `refShapes` gives each reference all its fields would have caught F1.
