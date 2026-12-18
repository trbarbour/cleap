# Report: step S8 (prototype: a number field of a pair under a constraint)

18 December 2026 · brief: `doc/TASK-S8.md` · design: `doc/DESIGN.md` D36, D41, L14, L17, Q24, Q27 · code: `KicsLean/PairField.lean` (new, general), `KicsLean/S8Matrix.lean` (new, the cases) · trace: `doc/TRACE.md` §78

**Status: complete, S8.0 to S8.5.** Every theorem of the brief (Z1 to Z8) is proved and every test (I1 to I4) is pinned. No definition of the search, the store, admission, validity or a class changed: the two new modules only add definitions beside them; the only other edits are the root import (`KicsLean.lean`) and the migration list (`scripts/check-classical.sh`).

- Every new theorem depends on at most `propext` and `Quot.sound` (some on none); the axioms are pinned in both modules. All checks of `doc/CHECKS.md` pass: C1 (299 files clean), C2 (`lake build --wfail`), C3 (R9: 0 declarations need `Classical.choice`; no violations), C4, C6, C7 (169 modules), CS1. No audit pin moved: nothing generated changed.
- Fable was consulted once, before the work, on the reading of X8 and the plan; the ruling is followed below (F6, F7) and nothing was escalated.

> **The valuation X1 asks for already exists, and the scalar lemmas carry over unchanged.** The scalar search builds it at every witnessed leaf: the map pinned to the solver's numbers, completed by type (`smodel`). The pins are decisions of the map, and the typed completion satisfies its map, so the pinned columns survive completion for any value type, a pair's field included. What was missing was the statement: one existential for a typed value of any type, not only the probe's value. X5 is opening by type, which costs one constructor binding and no column.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| Z1: `completion_misses` and the table (S8.0) | Done, pinned | `S8.completion_misses`, `S8.table` (`KicsLean/S8Matrix.lean`), by `decide`, no axioms |
| Z2: X3, the valuation of X1 for every model of the store (S8.1) | Done | `S8.z2`: from any model `m` of the store, one valuation holds for the branch, meets `ModelCert` at the raw columns of the expansion, and decodes `(x, x)` to `(n, n)` with `n ≥ 1` |
| I1: posted through both fields | Done, pinned | `S8.i1`: pair root `p` opened, `p.0 ~ p.1`, `x ≥ 1` on each; witness `[1, 1]`, one canonical column; `S8.i1_joint`: `p` decodes to `(n, n)`, `n ≥ 1` |
| I2: a model that gives `x` three | Done, pinned | `S8.i2`, `S8.i2_instance`: a solver proposing `[3]` is accepted by the leaf check; the pinned model decodes both fields to three |
| Z3: the lemma of X2 (S8.2) | Done | `pinnedModel_spec`, `pinnedModel_instance`, `joint_valuation`, and at the search's checked model `joint_of_leaf` (`KicsLean/PairField.lean`) |
| I3: a nested pair, the atom on the inner first field | Done, pinned | `S8.i3`: `q : ℕ × (ℕ × ℕ)`, `q.1.0 ≥ 1`; the pinned model decodes `q` to `(0, (1, 0))`; `S8.i3_joint` from `joint_of_leaf` |
| Z4: through the alias, both orientations, atom on either side (S8.3) | Done | `S8.z4`: the four branches hold under exactly the same valuations; `S8.z4_represented`: the same represented values on the roots; `S8.z4_joint`: each has the valuation of X1 with `(n, n)`, `n ≥ 1`; `S8.z4_leaves` |
| Z5: the contradiction | Done | `S8.z5`: with `x ~ y`, `x ≥ 1`, `y ≤ 0`: the canonical store has no model, no valuation holds, no valuation of X1 exists, and the leaf check refutes the branch |
| Z6: admission by type; the reading law; agreement (S8.4) | Done | `LiveT`, `liveTB`, `liveTB_iff`, `LinAtom.refsOKT`; `reach_liveT`, `liveT_reach_of_opened`, `LinAtom.refsOKT_of_refsOK`, `LinAtom.refsOK_of_refsOKT`; reading laws `liveT_decodes`, `liveT_canon_value`; `S8.z6` |
| Z7: an unopened pair root, `p.0 ≥ 1` | Done | `S8.z7`: admitted by type, refused today; the store through X5 (`p` opened) is built and witnessed `[1]`; one valuation holds for the **unopened** branch, meets the certificate, and decodes `p` to a pair whose first field is at least one. `holds_open_iff`, `open_one` |
| Z8: X8 | Done, with a finding (F6) | `LiveT.parent` (signature-independent), `typeCodeOf_prod_parent` (why X8 is vacuous here), `S8.z8` |
| S8.5: a pair-valued operand refused, with its message | Done, pinned | `S8.s85`: `refusalOf` gives `wrongType` with `p` opened and unopened; admission by type refuses it with the message of X7 (`S8.refusalT`) |
| I4: P5's and S7's pinned tests | Unchanged | no file of either step changed; the build runs their `#guard`s |
| No definition of the search, the store or a class changed | Done | the diff adds two modules and two list entries |

## 2. Design findings

**F1. X1 and X2: what Z3 needed, and the scalar lemmas.** `pinnedModel S D E m` is `smodel S` of the map with the store's pins added (`pinnedMap`). Z3's hypotheses are exactly the scalar ones: the branch is valid (`Branch.Valid`: well-scoped, compatible, references reachable and of number type, keys distinct), the store `E` is the exact store of the canonized log's columns, and `m` models `E.atoms ++ b.clog.toAtoms` (what the checker accepts). Nothing about the pair is a hypothesis: the value only has to be typed (`TermTyping.ValTyped`). The scalar pinning lemmas carried over **unchanged**: `pinned_decode` and `pinned_env` need only that the valuation satisfies the pinned map, and the typed completion does (`smodel_spec`). A field of an opened pair is an ordinary scoped ID with the number type code, so its pins are ordinary pins; `pinnedModel_spec` reads every store column, not only the log's, as the model does. The proof is the body of `branch_witnessed_model` with the solver replaced by any accepted model.

**F2. Where the joint conjunction was missing.** The search already returns, at each witnessed leaf, one valuation with all of X1's conjuncts, for the probe's own value (`branch_witnessed_model`). A P5 witness and an S7 model are two valuations only because the statements were separate. `joint_of_leaf` states the conjunction for **any** typed value of any type with `TermTyping` at the checked model; `joint_valuation` states it for any accepted model. Neither needs `Completes`.

**F3. The reading law as worded is weak.** "Decodes as a number under every valuation that satisfies the branch" follows from typing alone, for every ID of number type, live or dead (`liveT_decodes`: one line from `WellTypedValuation`). The law that carries the weight is the alias law: a live ID reads as its representative (`liveT_canon_value`). It is what makes the canonized store sound, and it fails for a dead field (`canon_value_dead`, step S6). It needs the parent's type to fix the arity (`TypeCode.arity_of_sole`): coherence alone does not reach the field of an unopened parent, well-typedness does.

**F4. What X5 costs in the store.** One constructor binding per unopened single-constructor ancestor of a demanded projection, at the representative; **no new column**, and nothing per leaf (X6). Opening loses no valuation that holds: a well-typed valuation already has the pair constructor there (`holds_open_iff`). On a valid branch one opening keeps the branch valid and makes the fields reachable (`open_one`), so the projection becomes S7's case and the store, the leaf check and the certificate are S7's, untouched. Z7 is that route, concretely. Not proved: the chain of openings for a projection below several unopened pairs (`open_one` repeated top-down, with the framing that opening one ID leaves the others undecided); this is the open obligation for P6.

**F5. Should admission be by type for every single-constructor parent?** Yes, with opening at the post. In this signature the single-constructor types are exactly the pairs (`TypeCode.sole`). Admission by type is a strict widening (`refsOKT_of_refsOK`) and agrees with today's where every parent on the path is opened (`refsOK_of_refsOKT`). With sums (Q21) a field's type would need the constructor, and only the decision step applies.

**F6. X8 is vacuous in this signature (Fable's ruling).** The type code of a field is the parent's field type, and only a pair has pair fields, so every pair-typed ID has pair-typed ancestors up to a root (`typeCodeOf_prod_parent`), and roots are always live. No pair lies below an alternative. The signature-independent content is proved: a dead parent has no live field (`LiveT.parent`), so a constructor below a dead ID does not make it live. The test is the nearest expressible case (`S8.z8`): a number root decided zero, whose field and the field's field are not live even with a constructor recorded below; and a field of an undecided number root is not live by type (two constructors), as today (M5). X8 gains content with sums (Q21).

**F7. "Undecided" reads through representatives.** `LiveT`'s type step asks `D.decision p = none`, the lookup at `D.canon p`. A parent aliased to a decided ID takes the decision step; a parent aliased to an undecided pair is opened at the representative (`addBind` adds the binding at `canon p`). Opening cannot conflict: the representative is undecided, so the binding is added as it is; a second opening of the same representative finds `ctor 0 2` and leaves the map unchanged.

**F8. X7.** Today's refusal classifies `p ≥ 1` on a pair root as a wrong type, opened or not (a root is always reachable). Admission by type refuses it for the same reason, with the message pinned in `S8.s85`. No relation on pairs is defined.

**F9. The contradiction through an alias.** With `x ~ y`, `x ≥ 1` and `y ≤ 0`, both atoms lie on one canonical column, and the reference solver with the interval closer refutes the leaf (`leafLabel … = none`), the same gain as REPORT-S7 F4.

## 3. What the search would have to change to use Z3

1. **Nothing in the valuation, the store, the leaf check or the certificate.** `leafLabel` and `branch_witnessed_model` already build Z3's valuation; `joint_of_leaf` gives the conjunction for any typed value.
2. **Admission at a post**: `refsOKT` in place of `refsOK`, and the post child carries the openings (`(canon p, ctor 0 2)` for each unopened pair ancestor, top-down) before the atom is logged, as the `assume` child carries bindings. Validity then holds as today (`Reach` in the opened map), by `open_one`.
3. **A `BranchTerm` instance for pairs** (P6), so that a pair program reaches the branch search at all.
4. **The chain lemma** of F4, and `refusalOf`'s classification for a field of an undecided number root (`deadField`, as today).

## 4. Proposals for `doc/DESIGN.md`

1. **Q27, projections**: answered for a number projection of a live pair: admitted by type (`LiveT`), stored after opening its unopened pair ancestors, read through representatives; a pair-valued operand stays refused (X7).
2. **D36/L17**: record that the public model of a witnessed leaf is one valuation for every typed value (`joint_of_leaf`), and that typed completion keeps the pinned columns (`pinnedModel_spec`), so a P5 witness and an S7 model need not be combined.
3. **D37**: admission by type for single-constructor parents, with opening at the post (F5, §3 item 2), the alias-free and opened-path cases as special cases.
4. **Reading law**: state it as the alias law (F3); decoding as a number is a consequence of typing.
5. **X8**: defer to Q21 (sums); record `LiveT.parent` as the signature-independent rule (F6).
