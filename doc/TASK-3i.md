# Task brief: KiCS2-for-Lean prototype, step 3i (generated code on the verified runtime)

15 December 2026 · Drafted by Claude for Timothy Barbour, with design advice from Fable · Follows `doc/REVIEW-19-22.md` section 7 and `doc/REVIEW-3Y-2D-T2.md` section 7

## Goal and scope

Steps 2d, 3y and T2 left three separate parts: a verified runtime in `KicsLean/`, a generator in `Cleap/` that targets a prelude, and a rigid-lift combinator that generated code doesn't call. This step connects them on **one end-to-end query**, so that a single kernel-checked theorem links an ordinary source definition to the exact set of ground answers that the real search reports:

> For fresh Peano variables `x` and `y`, the query `(add x y =:= two) &> x` is generated from `@[logic]` source. `Refining.search` reports an exhaustive result, and its instances are **exactly** `{0, 1, 2}`.

In order (stop order if time runs out; each part is useful without the later ones):

- **I0. Runtime preparation**, hand-written in `KicsLean/`.
- **I1. Type connection**: a generated Peano type and `Bool` get the runtime instances.
- **I2. Surface**: `=:=`, `&>`, and a query as a `Program`.
- **I3. Generated evidence**: refinement (monotonicity in fuel) and goodness for each generated unit, giving a generated `Refining` program.
- **I4. Source correspondence** for `add`.
- **I5. The milestone theorem**, with its controls.
- **I6. Sharing regressions** through the real search.
- **I7. Tier 2**: generated calls of the rigid combinators.
- **I8. Ground-witness recipes** (Q15), as data only.

Dependencies:
- I1 and I2 need I0.
- I3 needs I1.
- I4 needs I0 and I3.
- I5 needs I0–I4.
- I6 needs I1 only, since it needs `Normalize` and no proofs.
- I7 needs I1 and I3.
- I8 is independent.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. A negative result reported clearly, with the smallest failing case, is a success.

## Evidence this brief relies on

The advice for this brief included probes against `main` after PR 24. Claude re-ran them. They are not committed: they stand as evidence for feasibility, and step 3i turns them into tests.

| Probe | Result |
| --- | --- |
| Generated `add` (from `@[logic] def add` over the test `N`) compared with `KicsLean.add` | Same shape except argument order. A 30-line erasure `toRef : N.L → KicsLean.N.L` with `toRef (add.L n x y) = KicsLean.add.L n (toRef x) (toRef y)` holds by structural induction, and the hand-written `add.G_mono` script replays verbatim on the generated type. |
| The query composed by hand from generated `add`, `KicsLean.unify` and `KicsLean.ensure.L`, wrapped as `Refining` | `by decide +kernel` proves `Refining.search 8` exhaustive with values `[0, 1, 2]` and per-round counts `[(1,6,1),(2,9,1),(4,10,1)]`, and `search 2` not exhaustive. Axioms: `propext`, `Quot.sound`. About 6 s for the whole file. |
| `Cleap/` contents | No `=:=`, no guard, no `&>`: the query can't yet be written in source. |
| Semantic lemmas | No `sem`-level lemma for any tier 1 function: `add_adequate` is stated over `eval D`, and `RigidProofs.lean` notes that the valuation form is unproved. Both inclusions of the milestone need one. |
| Audit | A `Refining` value bundles a proof that uses `propext`, so the generated-declaration audit (C5, rule G3) would reject a generated `Refining` as it stands. |

## Inputs and layout

- **Design:** `doc/DESIGN.md`. Sections: Meaning, The transformation adapted to Lean, Strictness and termination. Decisions: D10, D12, D20, D22, D23, D26, D27. Open questions: Q12, Q15.
- **Earlier work:**
  - `doc/reports/REPORT-2d.md`, `REPORT-3y.md` (section 5) and `REPORT-T2.md`;
  - `doc/REVIEW-3Y-2D-T2.md` and `doc/REVIEW-19-22.md`.
- **Lean:** 4.25.0, core only. `lake build --wfail`, `lake test`, `scripts/check-forbidden.sh`, `scripts/check-compat.sh` and `scripts/test-checks.sh` must keep passing.
- **New files:**
  - `KicsLean/Transport.lean`: instances by isomorphism (J1);
  - `KicsLean/SemLemmas.lean`: valuation-level lemmas for `add`, `narrow`, `ensure`;
  - `Cleap/Meta/Proofs.lean`: emission of the per-unit evidence (J2);
  - `Cleap/Tests/EndToEnd.lean`: the milestone (I5);
  - `Cleap/Tests/Search.lean`: I6 and the combination tests;
  - `Cleap/Tests/Rigid.lean`: I7.
- **Existing files you may change:** `Cleap/` may now import any of `KicsLean/`, not only `KicsLean.Core`. Never `open KicsLean` in `Cleap`, because `Core` defines `N.L`, `Bool.L`, `coin` and `free`; qualify the names. Keep the hand-written `KicsLean` definitions. They are the reference that generated code is checked against.

## Rules

As in `doc/TASK-3y.md`, plus:

- **Allowed:** `decide +kernel` (already used at `Completeness.lean`) for closed computations over the real search.
- **Not allowed:**
  - `native_decide`;
  - new axioms;
  - in theorems, any axiom beyond `propext`, `Quot.sound` and `Classical.choice`;
  - in generated *definitions*, any axiom at all, as before.
- **Generated theorems are recorded and audited separately:** structural and free of `sorryAx`, and allowed the three axioms (J7).

## Decisions fixed for this step

Each decision lists the alternatives that were weighed and why the chosen one wins. These are design debates; a reviewer who disagrees should argue against the stated reason.

### J1. How generated types get the runtime instances

The search needs `Normalize`, `NonDet`, `ApproxOrder`, `Semantics`, `Unify`, `Agrees`, `Completes`, `LawfulProbe` and goodness for each lifted type in a query.

| Alternative | For | Against |
| --- | --- | --- |
| (a) Emit generated code at `KicsLean.N.L` directly | Smallest change; every instance and proof already exists | Bypasses `deriving Lifted`. Decodes into `Nat` rather than the user's type. Contradicts "generated types live in the user's namespace". Doesn't scale past the two hand-written types. |
| (b) Generate every instance and law natively | Uniform, no reference needed | `Agrees`, `Completes` and the unifier proofs are thousands of hand-written lines for two types. Not feasible in this step. |
| (c) **Generate the type, and get instances by transport across an isomorphism to a reference type** | Reuses every proved law. The generated part is small: `toRef`, `ofRef`, two round-trip theorems. | Needs one generic transport module, and a reference type per shape. |

**Decision: (c).**
- **What is generated:** `T.L.toRef`, `T.L.ofRef` and the round-trip theorems.
- **The transport module:** `KicsLean/Transport.lean` builds each class instance for any type isomorphic to one that has it.
- **Native `Approx` and `Good`:** generate these inductives natively, because per-unit proofs need their induction principles (J2). Link each to the reference by an iff.
- **Decoding:** decode into the source type (`Semantics N.L N`), through a generated decoder agreeing with the reference.
- **Narrowing:** `toRef_narrow` states how the generated `narrow` agrees with the reference (REPORT-3y section 5).
- **Fallback:** (a), reported as such.
- **Out of scope:** a universal term type with proofs done once. Record it as a design finding.

### J2. How generated code gets its refinement and goodness evidence

| Alternative | For | Against |
| --- | --- | --- |
| (a) Proof terms built alongside each lifted term in `liftExpr` | Most robust in principle; no tactic search | Triples the lifter, and couples every sharing fix to a proof fix |
| (b) Tactic scripts emitted as text | Easy to write | Fragile against matcher and `let` elaboration; failures are hard to diagnose |
| (c) Translation validation: prove generated = hand-written twin | Works (probe) | Needs a twin per function; no use for new definitions |
| (d) **Generic combinators plus a small head-directed tactic** | Proofs follow the generated shape. Lemmas are proved once per type shape and once per head symbol. | A unit that the tactic can't prove gets no evidence |

**Decision: (d).** Keep (c) for `add` as a cross-check.

- **Shape laws.** `RigidProofs.lean` already has per-type shape laws (`MonoTarget`, `SemTarget`, `ScopeShape`, `GoodScoped`, `KnownLaws`, `EmbedLaws`). Add `narrow` laws for monotonicity, goodness and `sem`.
- **Per `G` unit.** The generator emits the statement and `induction h with …`, one case per constructor of the native `Approx` or `Good`, as in the hand-written `add.G_mono` and `add.G_good`. It closes each case with `cleap_mono` or `cleap_good`. These are small tactics that try, in order: a hypothesis, a lemma registered for the head symbol, constructor congruence, and binder introduction.
- **Per fuel wrapper.** The fixed four-case pattern of `add_mono`; a conjunction for mutual groups (`half`).
- **Static consequence.** A unit whose proof fails is still generated, with no `Refining` instance, so only `searchAt` accepts it (H4 of step 2d). The generator reports it as information, not as an error. Test that `Refining.search` then fails to elaborate, pinned with `#guard_msgs`.
- **Scope.** First-order units are required. Units with closures or let-bound functions are optional, and their failure is a finding.

### J3. Source correspondence

`add_adequate` works over decision maps (`eval D`); the milestone works over valuations (`sem σ`).

| Alternative | Against |
| --- | --- |
| Derive the valuation form from `add_adequate` through `eval`/`sem` agreement | Needs the agreement for every term in a call, including guards inside arguments; long |
| Prove "sem is stable under `⊑`" and use refinement | That lemma doesn't exist and is not needed elsewhere |
| **Prove a fuel-bounded valuation lemma for `add` directly** | One induction; states exactly what the milestone needs |

**Decision:** prove these about the plain `def add` with `attribute [logic_narrowing] add`, so that the theorem mentions an ordinary Lean function. Repeat with `@[logic] def add` against its skeleton.
- **Sound:** `Coherent σ → sem σ (add.L n x y) = .value v → ∃ a b, sem σ x = .value a ∧ sem σ y = .value b ∧ v = add a b`.
- **Complete:** `Coherent σ → sem σ x = .value a → sem σ y = .value b → need σ x ≤ n → sem σ (add.L n x y) = .value (add a b)`, with `need` as in T2's A5.

Generating these for every definition is Q12, and out of scope.

### J4. Supply discipline for free variables

`Supply.idAt n s = .prog (n :: s)`, and a callee or `=:=` gets `site n s`.

**Decision:** prove the following once in `Cleap/Prelude.lean`, and rely on them instead of testing IDs alone:
- `idAt` is injective in `n`;
- IDs under `site n s` and `site m s` are disjoint for `n ≠ m`;
- an argument hole (`ID.arg`) is never a supply ID.

The alternative, tests only, can't rule out a collision that happens to give the right answers. Goodness and monotonicity can't see collisions either. Only the denotation theorem (T2 below) and these lemmas can.

### J5. Where tier 2 calls are generated

| Alternative | For | Against |
| --- | --- | --- |
| Generate a named adapter declaration per rigid function | Reusable | Cross-module name clashes for undeclared defaults; stale entries on failure |
| **Emit an inline `KicsLean.rigid1/2/3`, `rigidDec` or `rigidDec2` call at the call site, on let-bound arguments** | No new declarations. Sharing follows from binding arguments once (K8, K9). | Larger generated bodies |

**Decision: inline.**
- **Where:** the `noLiftError` site in `Cleap/Meta/Lift.lean` emits the call.
- **Rejected with a message:** arity above 3, and dependent or instance arguments.
- **One `Embed` class:** reconcile `Cleap.Lifted.embed` with `KicsLean.Embed`, and record the choice.
- **`Known` instances:** obtained by transport (J1).

### J6. Ground witnesses (Q15)

Record the recipe in this step, and connect it to the proofs later. `inhabitedTypes` (`Cleap/Meta/Admissible.lean`) records, for each type it marks, the first constructor that succeeded and the witness of each field. From that, emit a kernel-checked `T.default : T`. The proof-side use needs a sort-directed model, which is out of scope: `DecisionMap.build` defaults every ID to the untyped `.app 0 []`. Keep the conservative rejection until then.

### J7. Auditing generated proofs

A generated `Refining` value bundles a theorem that uses `propext`.

**Decision:**
- generate `run` as a plain definition and the refinement as a separate theorem;
- build the `Refining` value from the two in a declaration recorded as a *bundle*;
- extend `#audit_generated` so that plain definitions stay axiom-free, while theorems and bundles may use the three permitted axioms;
- pin the new rule in `Cleap/Tests/AuditSelfTest.lean` and in `doc/CHECKS.md`.

## Work

### I0. Runtime preparation (hand-written)

- `Refining.search` versions of soundness W3 and S3. Only `searchAt_wellScoped` and `searchAt_has_instance` exist per round, and `SoundAnswer` needs `a.map.WellScoped`.
- The `narrow` laws of J2, and the J3 lemma for `add`, `KicsLean.ensure` and `KicsLean.unify`, the last from `unify_sem`.
- A coherent valuation from a finite assignment of roots, or reuse `Valuation.ofRoots` (`KicsLean/Equality.lean`).
- `KicsLean/Transport.lean` (J1).

### I1. Type connection

- `deriving Lifted` additionally emits `toRef`, `ofRef` and the round trips, a native `Approx` and `Good` with iffs to the reference, the decoder, and the transported instances.
- Required for Peano `N` and `Bool`. Report every other type that `deriving Lifted` accepts but this step can't connect, such as `List` and `Prod`, whose multi-field unifier proofs are unproved even by hand.

### I2. Surface

- `a =:= b` inside logic definitions lifts to `KicsLean.unify (site n s) a' b'`.
- `b &> x` lifts to `KicsLean.ensure.L`.
- A query is a `@[logic] def` with no parameters, whose lifted form is a `Program`.

`=:=` returns `KicsLean.Bool.L` but generated guards consume the generated `Bool.L`, so cross through `ofRef`. Both are placeholders like `<|>`, with opaque skeleton constants (D6).

### I3. Generated evidence

J2 for every generated unit in the milestone (`add`, the query) and in the Peano shapes of `Cleap/Tests/Shapes.lean` (`half`, the mutual group). The result is `q.R : KicsLean.Refining _` for the query, audited as J7 says.

### I4. Source correspondence

The J3 lemmas. Cross-check against `toRef_add`, the translation validation of J2 (c).

### I5. The milestone

```lean
@[logic] def two : N := .succ (.succ .zero)
@[logic] def sumTwo : N := let x : N := free; let y : N := free; (add x y =:= two) &> x
```

With `r := sumTwo.R.search 8`, prove T1–T5 below. `N.L` has a function field and no `DecidableEq`, so compare results through a generated `toNat?`-style projection or the decoder.

### I6. Sharing regressions through the search

Y1.1–Y1.12 (`Cleap/Tests/Sharing.lean`) and B1–B7 (`Cleap/Tests/Boundaries.lean`) give the same answer multisets under `KicsLean.searchAt` as under the test enumerator, with exhaustive flags. This is a differential test of the enumerator against the verified search.

### I7. Tier 2

J5, tested through `Refining.search` or `searchAt`:
- a known argument: a well-founded function, such as `Nat.gcd`-style on embedded values;
- `let x := coin; mul x x` gives equal results only;
- a false `Decidable` precondition on `coin` gives one answer and no error;
- a `free` argument gives a narrowing cut where the tier 1 version is exhaustive (K5, K7);
- a rigid call inside a closure, and behind an alias;
- a tier 1 function applied to a rigid result (K10).

Contrast the flags with the tier 1 version (REVIEW-3Y-2D-T2 section 5.2).

### I8. Ground-witness recipes

J6. Tests:
- a single-constructor box;
- a recursive type whose base constructor comes second;
- a mutual pair with a base case in only one member.

## Theorems

All without `sorry`; axioms at most `propext`, `Quot.sound`, `Classical.choice`; `#print axioms` output pinned with `#guard_msgs`.

| Id | Statement | Requirement |
| --- | --- | --- |
| T1 | **Denotation, search-free:** `∀ v, answers sumTwo.R.run v ↔ ∃ w, add v w = two` | Required |
| T2 | **Concrete budget:** `r.flags.exhaustive = true` and `r.perRound` equals the generated program's pinned counts, by `decide +kernel` | Required |
| T3 | **Exactness:** `∀ v, (∃ a ∈ r.answers, ∃ σ, Coherent σ ∧ (σ ⊨ a.map) ∧ Instance σ a.value v) ↔ (v = 0 ∨ v = 1 ∨ v = two)`. Left to right: the I0 soundness theorems, then T1. Right to left: T1, then `Refining.search_complete` with T2. | Required |
| T4 | **No empty answers:** every `a ∈ r.answers` has a coherent instance (S3 for `Refining.search`) | Required |
| T5 | **Negative controls:** `(sumTwo.R.search 2).flags.exhaustive = false`, and `two` is not covered there. A comment states that E2's hypothesis is false at fuel 2, so no negative conclusion follows. A mutant `add x x =:= two` has the exact set `{1}`. | Required |
| T6 | J3 for `add` (sound and complete), for both the plain and the `@[logic]` source | Required |
| T7 | J4 supply lemmas | Required |
| T8 | `toRef (add.L n x y) = KicsLean.add.L n (toRef x) (toRef y)`, generated or proved by the generic tactic | Required |
| T9 | Monotonicity and goodness for `half` and the mutual Peano shapes | Optional; each failure is a finding |
| T10 | A2 and A3 of T2 instantiated at a generated rigid call | Optional |

## Tests

| Test | Check |
| --- | --- |
| E1 | `#guard` on the exact IDs of `sumTwo.L n []`: `x` and `y` distinct, each occurrence of `x` the same ID |
| E2 | A variable used three times across a call boundary; the same variable passed through `aliasH` and `forward` (B1, B3) and unified |
| E3 | I6 differential: Y1.1–Y1.12, B1–B7 under `searchAt` and the enumerator agree |
| C1 | Combination: free variable × alias or forwarding × `=:=` |
| C2 | Combination: shared choice × `=:=` × guard |
| C3 | `=:=` operand order with a cut operand (`succ zero =:= succ cut`) through the search: the flag says "cut", not "exhaustive" |
| C4 | A closure that captures a free variable, then unified |
| C5 | Tier 2 × shared free variable × guard |
| C6 | Mutual `half` under `=:=` |
| C7 | A guard that fails at low fuel and succeeds at high fuel: no negative conclusion from the low round |
| C8 | A definition without evidence: `Refining.search` on it fails to elaborate (pinned); `searchAt` works |

C1–C8 exist because step 3y's tests covered the brief's shapes but not their combinations, and Codex review then found 11 generator defects (REPORT-3y).

## Acceptance criteria

- [ ] `lake build --wfail` succeeds, and every existing check passes, with C5 extended as J7 says.
- [ ] T1–T8 are theorems with pinned axioms.
- [ ] E1–E3 and C1–C8 pass, or each failure is pinned and explained.
- [ ] Every generated definition is structural and axiom-free; every generated theorem uses only the permitted axioms; the audit confirms both mechanically.
- [ ] `doc/reports/REPORT-3i.md` is written, and `doc/TRACE.md` has a section for this step.

## Out of scope

- Proofs for `List`, `Prod` and multi-field unifiers. Pairs and lists may run under `searchAt`.
- Generated evidence for higher-order units beyond what J2's tactic proves.
- Returning the pair `(x, y)` from the milestone query.
- D9 native numbers and literals.
- A sort-directed model, and proved structured default ground terms (J6 records recipes only).
- Indexed families (D26), proof-carrying types, theories, CHR.
- A universal reference term type.

## What to report back

Write `doc/reports/REPORT-3i.md` with:

1. **Results table:** each theorem, test and part: proved or passed, passed with a stated workaround, or failed (smallest case, error).
2. **Design findings:** anything in `doc/DESIGN.md` or this brief that proved wrong, unworkable or underspecified, with evidence. In particular, whether transport (J1) and the head-directed tactic (J2) scale, and how large the generated proofs and their checking times are.
3. **Kernel timings:** T2, T3 and the per-unit evidence, with the fuel used.
4. **Choices made** that this brief didn't fix.
5. **Recommendations** for D9 and for lifting lists and pairs with proofs.

Propose changes to `doc/DESIGN.md` in the report, not in the design itself.

## Trace

| Item | Requirements and decisions |
| --- | --- |
| I0, T3, T4 | L4 (denotation, soundness and completeness), D12, D23 |
| I1, J1 | L8 (existing types), D2, D6 |
| I2 | D10 (`=:=`), D6 (placeholders) |
| I3, J2, J7 | L3, L9 (structural, kernel-checked), D22 (generated code comes with goodness proofs) |
| I4, J3, T6 | Q12 (adequacy), L4 |
| I5, T1–T5 | L4, L6, D12, D23; REVIEW-19-22 section 7 |
| I6, E3 | L5, D27 (sharing) |
| J4, T7, E1, E2 | D11 (supplies), D27 |
| I7, J5 | L8, D20 (tiers) |
| I8, J6 | Q15 |
| C1–C8 | REPORT-3y lessons; L5, D27 |
