# Report: step V9 (the source rule for a pair result, generated; a guard as a third reader)

19 December 2026 · brief: `doc/TASK-V9.md` · design: `doc/DESIGN.md` D34, D41, D42, Q24 · code: `Cleap/Bridge/PairEnvGuard.lean` (V9.1, L1), `Cleap/Bridge/PairEnvKit.lean` (the per-field rules), `Cleap/Meta/PairEnvEmit.lean` (V9.3 to V9.5, the emitter `#logic_pair_source`), `Cleap/Std/ProdInst.lean` (one owner instance, F3) · tests: `Cleap/Bridge/PairEnvGuardTests.lean` (L2 to L5), `Cleap/Bridge/PairEnvGenTests.lean` (L6, L7, M1 to M6) · trace: `doc/TRACE.md` §93

**Status: V9.1 to V9.5 complete.** Every theorem and test of the brief is proved or passes. Fable was consulted twice during the step (no escalation either time). Its first ruling set the emitter's architecture and is recorded as a disagreement with W7's wording (F2). The second added one instance to the product owner (F3). No statement of step P9 changed, and `PairGen.lean` and `PairTarget.lean` are untouched.

> **One final valuation for three readers.** The guard is a reader of the realisation, with a field's protection. L1 merges all three readers in one step (`MergeExt3`), which is the only sound form, because pairwise merging admits `three_readers` (L3). `env_rule` is L1's case of a guard that always succeeds, proved from L1. The emitter generates `q.source` for four queries (`nestQ`, a shared-plus-private pair, a failing unused binding, and `x =:= 0 &> (x, y)`). It applies one rule each time, builds every obligation from a closed per-field rule set, and registers the result through the existing check. It refuses a pair below a choice, a pair cut by fuel and a recursive field by name.

## 1. Criteria, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| L1 | Done | `SourceLevel.env_guard_rule` (`PairEnvGuard.lean`): for a program that is `guard (g n) (C n) (mk (A n) (B n))` at every fuel, and the source `lets bs (ec &> (e₁, e₂))`. The premises: `hbs`; `hbc`, asked only for environments in which the guard **and** both fields derive (W3); `sG`/`sA`/`sB`; `cG` (the guard's success at a realisation is the constraint's truth at an `ExtG`-extension), `cA`/`cB` (`Ext`); and one three-way merge `hm : MergeExt3`. `env_rule_of_guard`: `env_rule`'s statement, from `env_rule`'s premises, by L1 with the guard `one` and the constraint `bind []` (it doesn't use `env_rule`). Standard merges: `merge3_same`, `MergeExt3.of_reads` (read sets `X ++ K·`, private parts pairwise disjoint, every reader monotone at a fixed valuation). Axioms: L1 `[propext]`, `MergeExt3.of_reads` `[propext, Quot.sound]` |
| L2 | Done | `guardQ := let x := free; let y := free; (x =:= zero) &> (x, y)`; its lift is `guard [2] (bind [([0], ctor 0 0)]) (mk (hole [0]) (hole [1]))` at every fuel (`guardQ_root`, `cases n <;> rfl`). `guardQ_source` by L1 with the kit's rules, `MergeExt3.of_reads` with the guard's private root `[2]`. `guardQ_answers`: `(u, v)` is an answer iff `u = 0` |
| L3 | Done | `three_readers` (no axioms). `c3P`, over three Boolean roots, has a guard and two fields with exactly those requirements: `l3_pairwise` (each two jointly satisfiable), `l3_joint_none` and `l3_none` (no answer). `l3_no_merge`: `MergeExt3 extAny extAny` fails at named witnesses `σbits`, so L1's joint premise is where the rule refuses |
| L4 | Done | `l4_independent`: for every `j`, the witness `σg 1 j` makes `x =:= 0` hold at the guard's own reading and `x = 1` at the field's. The pair `(1, j)` that an independent witness would claim is not an answer (from `guardQ_answers`). `l4_guard_rule_refused`: P9's `guard_rule` doesn't apply: every read set of the pair `mk hx hy` contains the guard's root `[0]`, so no support of the guard is disjoint from it |
| L5 | Done | `c5Rev`: the choice between `(0,0)` and `(1,1)` pushed into the fields at one shared ID, with the second field's table reversed (`bitRev`). `l5_antidiagonal`: the answers are `u ≠ v`. `l5_refused`: `(false, true)` is an answer and is no observation of the source choice |
| L6 | Done | `#logic_pair_source nestQ` and `#logic_pair_source shareQ` (`shareQ := let x := free; (x, let z := free; z)`). `l6_same`: `nestQ.source = nestQ_source` (step P7) and `= nestQ_source_env` (step P9), by `rfl` on the proofs, so the statements are one. `shareQ_answers`: every pair is an answer |
| L7 | Done | `#logic_pair_source guardQ`; `l7_same : guardQ.source = guardQ_source` (L2's hand statement) |
| M1 | Done | Refusals pinned: `choiceQ` is "a pair below a choice"; `recQ` (`(x, add x y)`) is "a pair with a recursive field: field [2] changes with fuel"; `#logic_pair_shape PairOutside.cutP` is "a pair cut by fuel: the program is `cut` at fuel 0 and a pair from fuel 1". The surface gives no generated pair cut by fuel (recursion lives inside a field), so the cut is shown on P9's hand program through the same shape check. `choiceQ` types (`#logic_typing`, since F3) and is still refused by shape |
| M2 | Done | Each report says, per field and for the guard, which extension it takes. `nestQ` and `failQ` take `extSame` (merge `merge_same`). `shareQ` field 2 takes `extAgree [[0]]` (private root `[1]`), with field 1 "keeps the realisation, stated as `extAgree`". `guardQ` uses `extAgree` for all three readers, the guard with its own private root `[2]` |
| M3 | Done | `failQ := let _z : N := failed; (0, 1)`: generated; the report says "failed, ⊥ (not demanded)" |
| M4 | Done | Each `#logic_record` shows the evidence: the theorem, the two encodings and the generated typing; no hand lemma about the query. Axioms pinned: `nestQ.source` `[propext]`; `shareQ.source`, `failQ.source`, `guardQ.source` `[propext, Quot.sound]` |
| M5 | Done | Each registration is accepted as `source` by `#logic_pair_source`, through `registerCapability` (unchanged); the record shows the typed route; no conservation is asked |
| M6 | Done | `PairEnvGuardTests` and `PairEnvGenTests` are imported by `Cleap.Bridge.AuditAll`; the global audit pin re-pinned (after merging main with step V10: 1936 declarations, 6244 proofs); `lake exe coverage` passes. `E4Boundary`'s comparison of the two scope rules re-pinned too: the new generated proofs reach the kit's lemmas, which the old rule ("under `Cleap`, outside `Cleap.Tests`") counted and the inventory's rule doesn't, because the kit is in the example tier (it imports `Cleap.Tests.OpenAnswer` for Peano numbers, and P9's `PairEnv` is already an example) |
| No statement of P9 changed; `PairGen`, `PairTarget` untouched | Done | New modules only, plus one owner instance (F3) and the inventory, audit and text-check lists |
| Checks | Done | `lake build --wfail`, `lake test`, `lake exe inventory`, `lake exe coverage`, `lake exe audit`, `check-forbidden`, `check-classical`, `check-compat`, `check-source-deps`, `check-owner-imports`, `test-checks` |

## 2. Design findings

**F1. What the guard's reader needed that a field's doesn't** (W2, D34; the brief's first question). Three things, all small.

1. Its observation is the truth of a constraint, not an instance. So soundness reads `(C n).holds σ = true` and completeness yields a witness where it holds.
2. Its locality is the support of the constraint (`ReadsG`, by `csupp`), with alias targets counted (`readsG_bind`, from `PairComplete.bsupp`). An atom constraint reads nothing in the binding meaning (`readsG_atom`), because there an atom never holds (F5).
3. Its fuel monotonicity is of `holds (C n)` at a fixed valuation (`MonoG`), as `Mono` is for a field (W5).

The guard's ID is its own private root. `bind` is at `[2]` in `guardQ`, outside the fields' read sets, and `MergeExt3.of_reads` takes it from the guard's witness. No new extension was needed: `extAgree X` serves the guard as it serves a field (W4). What the guard did need is the **joint** merge. The rule's conclusion has one valuation for all three readers, and that is the whole difference from `guard_rule`.

**F2. Fable's ruling on the emitter's architecture: a per-field rule layer, not `Snd`/`CmpF`** (W7; disagreement with the brief's wording, recorded). W7 says the emitter takes "each field's soundness and completeness obligations from the existing per-field evidence". The existing evidence is `Snd`/`Cmp`/`CmpF`. Those are stated for numbers and for valuations built from roots, while `env_rule`'s premises quantify over **every** OK valuation. Fable ruled for a generic layer, `PairEnvKit`. It has a class `HoleScalar` (holes realise every value; laws per instance, Bit and Peano numbers) and a descriptor `Real` of how bindings are realised (a `free` one by the hole on its root, a `failed` one by `⊥`). It has five rules, each for every OK valuation: `var`, `pair`, `const`, `priv`, and `guard` (`x =:= c`, shared `x`, nullary `c`). The conditions, all met:

- no bundled obligations (each rule's result is a separate argument of `env_rule`);
- a closed rule set, anything else refused by name;
- the program's shape by a proved equation at every fuel;
- only `extSame`/`extAgree`, never `extAny`, and the report says which;
- the guard's own root is its private root;
- a failed binding realised by `⊥` (top only for `free`);
- L6's statement checked against the hand proofs by example (`l6_same`);
- the kit doesn't import `PairEnvTests`.

Proposal P1 asks for the every-valuation form of `Cmp`/`CmpF`, which P11's join meets (F7).

**F3. The product owner lacked the constructor-typing capability; one instance added** (D42, Q24; Fable's second ruling; disagreement with the brief's module list, recorded). `#logic_pair_source guardQ` failed at registration because `guardQ.typed` did not exist. The typing generator needs `TypedShape (Prod.L α β) (α' × β')` for a guard or a choice at the top, and the owner's hand-written instances (`Cleap/Std/ProdInst.lean`) had none. A derived lift gets it from `Connect.lean`. The brief allows new modules only. Fable ruled to add `instTypedShape := ⟨.fail, .cut, .choice, .guard⟩` (the four `Prod.L.TY` constructors) in the owner module, D42's place for owner instances, and nowhere else. It has no field premise; its axioms are pinned (`[propext, Quot.sound]`); the owner module's only other edit is its import of `KicsLean.SortedGeneric`. It is its own commit. The ownership scan (`check-owner-imports`) and the diamond test (`ProdDiamond`) still pass. M1 still refuses `choiceQ` by shape, and now pins that it types. The finding: the owner's capability set was checked by hand, so a capability a derived lift has and an owned one lacks went unnoticed until a generator asked for it (P2).

**F4. Three readers generalise to any number; pairwise merging to none** (the brief's second question). `MergeExt3.of_reads` uses only these facts: each reader reads `X ++ Kᵢ n`; the `Kᵢ n` are pairwise disjoint and disjoint from `X`; each reader is monotone at a fixed valuation; and `max` of the fuels. The merged valuation is the iterated `merge (K₁ n) σ₁ (merge (K₂ n) σ₂ (… σₖ))`, and each reader's agreement is two cases (`X`, or its own `Kᵢ`). So an `n`-reader `MergeExtN` over a list of readers follows by induction with the same proof. It wasn't built, because nothing in scope has a fourth reader (a guard in front of a pair of pairs is still three readers, since `pair` is a field rule). The negative side generalises too. For any `n ≥ 3`, `n` requirements can be jointly impossible with every `n − 1` of them feasible (the parity of `n` bits), so a merge of fewer than all readers at once is unsound for every `n`. That is a remark, not a theorem in the tree.

**F5. What an atom guard changes** (the brief's fourth question; out of scope, stated). In the binding meaning a guard whose constraint is an atom never holds (`readsG_atom` is vacuous for that reason). An atom guard therefore has no answers in `answers`, and L1 applies only vacuously. In the joint meaning (`doc/TASK-P11.md`), an atom holds at a valuation through the numbers its IDs denote. L1 would need three things there:

- `ReadsG` to count an atom's IDs, with their subtrees, in its read set;
- `MonoG` for the atom at a fixed valuation, which holds once its IDs are decided;
- a `cG` that may extend the realisation on the atom's private IDs only.

The rule itself doesn't change: `env_guard_rule` is stated for any `C n` with `holds`, and the joint meaning's `holds` would replace it through the same premises. The emitter's `guard` rule would gain an atom case, which is a per-rule addition to the closed set.

**F6. What the emitter had in hand and what it computed** (W7, the brief's third question).

- **In hand:** the source term (`Extract.ofDecl`); the lift (`programOf`); the fixed statement (`statementOf .source`, which needs `q.typed`, F3); `env_rule`/`env_guard_rule`; the registration check.
- **Computed by inspection:** the telescope of bindings and the pair or guarded pair below it. Each field is matched against its target, giving the rule tree `var`/`pair`/`const`/`priv`. The roots: each `free` binding's root is the hole the fields use for it (found in the target), each private root likewise, and the guard's ID. The protected set `X` is the shared roots. The extension per field follows from whether it has a private root.
- **Proved in the emitted term, not trusted:**
  - the shape at every fuel (`cases n <;> rfl`);
  - read sets and disjointness by `decide` on literal root lists;
  - root typing and distinctness of `Real` by `decide` (`instDecTyped`);
  - each rule's side conditions (`Const` tables per type: `const_bit_zero`, `const_bit_one`, `const_n_zero`);
  - `Mono.const`/`MonoG.const`, since every field in the first shape is constant in fuel.

Nothing about a query is a hand lemma (M4). The emitter checks fuel 0 and 1 for a quick refusal; the theorem's equation covers every fuel.

**F7. What P11's join needs from this theorem** (the brief's fifth question).

1. The generated `q.source` is registered as `source` with the fixed statement `SourceLevel q.ctx (source% q) Faithful.enc q.L`, so the join can find it by capability, as for scalar queries.
2. The milestone's query has a constraint `p.0 ≥ 1` on a free pair. That is an atom guard, which is F5: the joint meaning, atom IDs in `ReadsG`, and an atom case of the `guard` rule.
3. A **free pair** is a binding of pair type, which `Real` doesn't realise yet (only scalar holes). It needs a `HoleScalar`-like class for `Prod.L` whose hole is the pair root and whose fields are its projections. P9's `c5_source` (projections of one pair root) is the hand form.
4. The join meets the evidence gap of F2. The search side's per-field evidence is `Cmp`/`CmpF` over root-built valuations, and the source side's is for every OK valuation. Either the join restricts to root-built valuations (P9's `merge_val` gives that form) or `Cmp`/`CmpF` gain the every-valuation form (P1).

**F8. A failed, unused binding is realised by `⊥`, and `hbc` is then trivial** (W3, M3). With `Real`, every `free` binding is realised by a hole and every `failed` one by `⊥`. Then `hbc_of` proves the realisation premise for **every** environment the bindings derive, not only those the readers use. A derived value of a `free` binding is below the total value `top w` put on its root, and `⊥` is below anything. So W3's conditional form is needed for bindings whose terms compute (a later shape), not for `free`/`failed`. `env_rule`'s conditional premise accepts the stronger fact unchanged.

**F9. Read sets by subtrees, and where the guard's ID sits** (D41). The guard's `bind` reads its target root `[0]` with its subtree, and its own choice ID `[2]` is a separate root, not a child of a field. `MergeExt3.of_reads` therefore takes `KG = [[2]]` disjoint from `X = [[0], [1]]`. Had the generator put the guard's ID under a field's root, the disjointness `decide` would fail and the emitter would refuse, rather than produce a false theorem.

**F10. Choices (W8).** The emitter distributes no choice; `choiceQ` is refused by shape. L5 is the test of W8's condition: reversing one field's table at a shared choice ID (keeping the selector and the arity, but breaking the correspondence of payloads) gives the anti-diagonal.

## 3. Proposals to `doc/DESIGN.md`

- **P1 (D34, Q24).** Give `Cmp`/`CmpF` (and `Snd`) an every-OK-valuation form beside the root-built one, or record that the source-side kit (`PairEnvKit`) is the per-field evidence for `env_rule` and the search side's is `Cmp`/`CmpF`, with the join (P11) converting at root-built valuations (F2, F7).
- **P2 (D42).** Let the owner registry check an owned lift's capability set against what a derived lift of the same shape gets (`TypedShape`, `Semantics`, `Faithful`, typing), so that a missing owner instance is found by a check, not by the first generator that needs it (F3).
- **P3 (D34).** Record L1 as the rule for a guarded pair: the guard is a reader with a field's protection, merged jointly with the fields (`MergeExt3`); `env_rule` is its case of a guard that always succeeds; `guard_rule` stays the form for a guard on disjoint roots. Record that merging fewer than all readers at once is unsound for any number of readers (F4).
- **P4 (D34, W3).** Record that with `free` realised by a hole and `failed` by `⊥`, the realisation premise holds for every derived environment, and W3's conditional form matters only for bindings that compute (F8).
- **P5 (Q24, P11).** For the milestone's join: a realisation for a free pair binding (a hole on the pair root, fields as projections), and an atom case of the `guard` rule in the joint meaning, with the atom's IDs in `ReadsG` (F5, F7).
