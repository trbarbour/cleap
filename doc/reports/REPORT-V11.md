# Report: step V11 (the joint source theorem, generated; the milestone closed)

19 December 2026 · brief: `doc/TASK-V11.md` (amended after `doc/REVIEW-S11-V12-G1-P12-E6.md`) · design: `doc/DESIGN.md` D34, D38, Q26 · code: `Cleap/Bridge/PairEnvJoint.lean` (new), `Cleap/Bridge/PairEnvAtom.lean` (new), `Cleap/Bridge/PairEnvKit.lean` (`HoleScalar` totality, the pair instance), `Cleap/Bridge/PairEnvGuard.lean` (`env_guard_rule` re-proved), `Cleap/Std/ProdProjSem.lean` (the realisation law), `Cleap/Meta/PairEnvEmit.lean` (the joint route) · tests: `Cleap/Bridge/V11Tests.lean` (new), `Cleap/Bridge/B8Client.lean` (now the fresh client), `P11Surface`, `P11Client`, `P11Query` (notes) · trace: `doc/TRACE.md` §99 · review during the step: Fable (ruling 1, /mnt/project-files/v11/fable-ruling.md)

**Status: V11.0 to V11.5 done; K1 to K5 met, K6 as pinned refusals; T3's scratch run not made (stop order).**

> **P11.6 is closed.** The milestone query's fresh client (`Cleap.Bridge.B8Client`) holds the query's import, `#logic_pair_source qa` and `#logic_derive_claims qa`, and no proof about `qa`. The emitter generates `qa.sourceA` with the statement of P11's hand proof (`rfl` on the types) and registers it as `source`; B8's command derives certification, soundness, coverage and correctness from it, at the default schedule and at `B7FastA.fast`. None of the emitted claims reaches P11's hand claims or its hand joint source theorem.

No claim statement changed. Nothing renamed. `doc/DESIGN.md` not edited.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| V11.0 | Done. Today's refusal (`#logic_pair_source qa`: "a guard whose body `var` is not a pair") was pinned in `P11Surface`; it is replaced by a note there, and the command now runs once, in the client | `P11Surface.lean` |
| K1 (J1) | Done. `hole_real`: under a coherent valuation in which the root holds a ground term of a product code, the pair hole means `v` iff the field holes mean `v.1`, `v.2`. The reverse direction takes the parent's constructor from the root's typing (`prod_shape`) and each child's term from coherence (`children_eq`). `hole_real_typed` types the children, so the law applies again inside a nested pair (`nested_real` at `(N × N) × N`) | `ProdProjSem.lean`; `V11Tests.lean` |
| J1, one root | Done. A free pair is one `Real.free` root through a `HoleScalar` instance for `Prod.L` built from its fields' (`instHolePair`). `HoleScalar` gains a totality law (`gr_onto`) and `decode_gr`, given for `Bit`, Peano numbers and pairs. Two fresh scalar holes are not used anywhere | `PairEnvKit.lean` |
| K2 (J2, J3) | Done. Key: `q.guard_shape`, emitted per query (`cases n <;> rfl`), and `guard_atom_semA`/`guard_atom_value` per owner, for any key. Truth: `truth_congr` (an atom's truth depends only on its terms' IDs), generic. The reader pair `GSA`/`GCA`: the source guard `let y := x.k; atom r [(c, y)] d` derives success in the realisation iff the posted single-term atom on `.arg k (.prog q)` is true at the valuation | `PairEnvAtom.lean` |
| K3 (J4, J5) | Done. `env_core` concludes `Obs (lets bs (ec &> e)) (enc w) ↔ ∃ n σ, OK S σ ∧ G n σ ∧ R n σ w` from a guard reader `G` and a result reader `R`, with no meaning of programs. `SourceLevelA.env_rule2` is the joint corollary; `SourceLevel.env_guard_rule` keeps its statement and is re-proved from the core (its axiom pin unchanged, `[propext]`). The fold: `Completes.of_keep`, `Completes.and` | `PairEnvJoint.lean`, `PairEnvGuard.lean` |
| K4 | Done. `#logic_pair_source` has a joint route: a program `guard g (.atom a) T` at every fuel, a reader's term `let x₁ := free; …; (let y := xᵢ.k; atom …) &> e`. It emits `q.guard_shape` and `q.sourceA` (one application of `env_rule2`), registers `q.sourceA` as `source`, and never emits both `q.source` and `q.sourceA`. `type_of% @qa.sourceA = type_of% @qa_sourceA` by `rfl` | `PairEnvEmit.lean`; `B8Client.lean` |
| K5 | Done. **Closes P11.6.** `qa.correct` and `qa.correct_at.Cleap.Bridge.B7FastA.fast` through step B8's command, in a client with no proof about `qa`; the emitter's and the claims command's first requests run under the registration check (recorded 2, and 4, remainder 0) | `B8Client.lean` |
| K6 | Pinned refusals. `m6`, `m7`, `m8` open the pair with `match`, which the lift makes a choice at the pair's root: "a pair below a choice" | `V11Tests.lean` |
| T1 | Done. `i2` (the atom on the second field): its own `i2.sourceA` is generated; as `qa`'s `source` it is refused, "differs in: the reading, the program" | `V11Tests.lean` |
| T2 | Done. `i3` (atom on one free pair, result another): `i3.sourceA` generated with two pair roots; as `qa`'s `source` refused, "differs in: the context, the reading, the program". P11's mutant module keeps the witness `(0, 0)` | `V11Tests.lean`, `P11Mutants.lean` |
| T3 | Done in the nearest accepted form, `let p := free; atom!(1 ≤ p.1) &> (p, p)` (the lifter refuses a projection outside an atom). Generated with one root read twice; every represented value has its two pairs equal (`t3_diag`). The scratch run with two fresh holes was not made (F4) | `V11Tests.lean` |
| T4 (J7) | Done. `atom!(0 * a ≤ 1)` on a `match`-opened pair: the reader keeps the zero term, so `headDemands` sees the demand and accepts the `match`; the pinned source term has `(0, x)`. Simplifying the term away would make the reader refuse and the pin fail | `V11Tests.lean` |
| T5 | Done. V9's queries keep their pins (`PairEnvGenTests`, `PairEnvGuardTests`) with `env_guard_rule` derived from the core | build |
| Acceptance 1 | `qa_sourceA` kept in `P11Query` as the reference for K4 and as the hand fixture of step B8's refusal tests, registered nowhere (F5) | `P11Query.lean` |
| Acceptance 2–4 | Done: the client; axioms of generated declarations `propext`, `Quot.sound`; the audit job loads the client and `V11Tests` (pin: 2214 declarations, 7646 proofs, from 2206 and 7602), the registration fixture covers the emitter | `AuditAll.lean`, `B8Client.lean` |

## 2. Findings

**F1. The realisation law is enough for a nested pair**, applied once per level: `hole_real` needs the root typed; `hole_real_typed` gives the children their codes. Nothing per depth. The emitter itself reads pairs of numbers only (`nat × nat` roots); a pair of pairs on one root is refused by name (the reader lemmas `GSA`, `GCA`, `FS.proj` are stated for number fields).

**F2. J3's separation costs one lemma per owner and projection, not per atom shape.** The key equation is per query and generated; the dependency of truth on IDs is one generic lemma; the reader pair is one lemma pair covering every single-term atom (any coefficient, constant, relation) on either field of a number pair. An atom of two or more terms is refused; covering it needs `sumRead` over several projections, a generalisation of `GSA`/`GCA` and not a new idea.

**F3. One root, by the existing kit.** Fable's simplification (a `HoleScalar` instance for `Prod.L`) worked without a second `Real` constructor: `Real`, `realise`, `FS.var`, `FC.var` are unchanged. It needed two laws on `HoleScalar` (totality `gr_onto`, `decode_gr`); the class name is now a misnomer for the pair instance (recorded, not renamed).

**F4. T3's scratch run** (two fresh holes in place of J1, the generated proof failing) was not made: stop order (Fable: T4, then T3's scratch record, then K6). By construction it would fail at `FC.var` for the second occurrence: two holes on two roots give two independent pairs, and `t3_diag` would not hold of the program the realisation then describes.

**F5. Acceptance 1, the hand proof.** The brief allows deleting `qa_sourceA` or keeping it in a test as K4's reference. It stays in `P11Query` (a query module), because P11's reference claims and four of step B8's test modules (`B8Refusals`, `B8Bypass`, `B8Abbrev`, `B8Diamond`) use it as a hand theorem with the fixed statement. It is registered nowhere; the client generates its own.

**F6. The fold (J5) needed only its valuation-keeping step.** Every reader of the fragment keeps the realisation; a private unknown beside an atom guard (which would need an `extAgree` step) is refused by name.

**F7. K6.** The alias queries open the pair with `match`; the lift puts a choice at the pair's root, so the emitter refuses before the guard. Covering them needs a rule for a pair `match` against a choice (the binding meaning's `Real` for an opened pair) together with `=:=` between fields, out of scope (D10).

## 3. Proposals (for the next design round; `doc/DESIGN.md` not edited)

1. **D34/D38:** record that the environment rule is meaning-free (`env_core`) and that the binding and joint rules are its corollaries; V9's rule is one of them.
2. **Emitter:** extend the joint route to multi-term atoms on several projections (F2) and to fields of other scalar types, by generalising `GSA`/`GCA`.
3. **Kit:** rename `HoleScalar` to say what it is (a type whose holes realise every value, scalar or pair) in a rename round.
