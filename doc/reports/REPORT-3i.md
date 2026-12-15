# Report: step 3i (generated code on the verified runtime)

15 December 2026 · brief: `doc/TASK-3i.md` · code: `KicsLean/` (new runtime lemmas), `Cleap/` (generator and tests)

All nine parts of the brief, I0–I8, are done in its order, one pull request each (PRs 26–35), plus PR 32 for the operator scoping that Tim asked for mid-step. The milestone holds on generated code:

> `sumTwo := let x := free; let y := free; (add x y =:= two) &> x` is written in the surface language. `sumTwo.R.search 8` reports an exhaustive result, and its instances are **exactly** `{0, 1, 2}` (T3, `Cleap/Tests/Milestone.lean`), with axioms at most `propext`, `Quot.sound` and `Classical.choice`.

Every acceptance criterion is met:
- `lake build --wfail` succeeds, and every existing check passes (`lake test`, `check-forbidden`, `check-compat`, `test-checks`).
- T1–T8 are theorems with pinned axioms.
- E1–E3 and C1–C8 pass. Two definitions without evidence are pinned in C8, with their reasons.
- `Cleap/Tests/Audit.lean` checks mechanically that every generated definition is structural and axiom-free, and that every generated theorem and bundle uses only the permitted axioms: **509 generated declarations and 289 generated proofs**. Generated code calls some plain Lean functions rigidly (tier 2); those functions are audit boundaries, and the audit doesn't look inside them.
- `doc/TRACE.md` section 11 has one row per part.

Optional T9 is half done: monotonicity is generated for `half` and the mutual shapes, but goodness for them isn't. Optional T10 is not done.

## 1. Results

| Item | Result | Evidence |
| --- | --- | --- |
| I0 runtime: W3/S3 for `Refining.search`, J3 lemmas for `add`, `ensure`, `=:=`, `narrow`, transport, reference milestone | Proved | `KicsLean/SearchSound.lean`, `SemLemmas.lean`, `Transport.lean`, `ReferenceMilestone.lean` |
| I1 type connection (Peano and two-constant shapes) | Passed: `toRef`/`ofRef`, round trips, seven transported instances, `toRef_narrow` | `Cleap/Meta/Connect.lean`; `Tests/Connect.lean` |
| I1 types that `deriving Lifted` accepts but can't connect | Reported by `#logic_connection`. These are `List`, `Prod`, multi-constructor types with fields, and the X3 types other than Peano and `Bool`. Since I6 they get a probe-only `Normalize` | `Tests/Connect.lean` |
| I2 `=:=`, `&>`, queries | Passed (Q1–Q6). `=:=` at an unconnected type is refused with a message | `Tests/Constraints.lean`, `Tests/Operators.lean` |
| I3 generated evidence | Passed for `add`, the query, `half`, `isEven`/`isOdd` and `hE`/`hO`, and for closures (C4) and aliases (C1) | `Cleap/Meta/Evidence.lean`; `Tests/Evidence.lean` |
| I4 / T6, T8 | Proved, for both the plain `def add` with `logic_narrowing` and the `@[logic] def` against its skeleton | `Tests/Correspondence.lean` |
| I5 / T1–T5 | Proved. The mutant `add x x` has exact set `{1}` | `Tests/Milestone.lean` |
| I6 / E3: Y1.1–Y1.12 and B1–B7 under `searchAt` vs the enumerator | Passed (24 programs, plus two controls) | `Tests/SearchDiff.lean` |
| I7 tier 2 inline calls | Passed RK1–RK7. Instance and implicit arguments are checked (two Codex findings, section 2.4) | `Cleap/Meta/Lift.lean` `liftRigid`; `Tests/Rigid.lean` |
| I8 ground-witness recipes | Passed W1–W6. The witness is linear in the recipe graph, and constructor universes follow the reached type (two Codex findings) | `Cleap/Meta/Admissible.lean`; `Tests/Witness.lean` |
| T7 (J4) supply lemmas | Proved (`propext` only) | `Cleap/PreludeProofs.lean`; `Tests/Combinations.lean` |
| T9 | Monotonicity: passed. Goodness: generated only through transport for queries; no native per-unit goodness (finding 2.2) | `Tests/Evidence.lean`, `Tests/Milestone.lean` |
| T10 | Not done. A tier 2 call has no monotonicity lemma, so a query with one gets no `R` (C8, `c5`) | `Tests/Combinations.lean` |
| E1 exact IDs of `sumTwo.L n []` | Proved: `x` is `prog [0]` at both uses, `y` is `prog [1]`, and `=:=` gets site `[2]`, which is disjoint from both by T7 | `Tests/Combinations.lean` |
| E2 a variable used three times across a call; through `aliasH` and `forward` | Passed: `{1}` and `{1}`, exhaustive | ″ |
| C1 free × alias × `=:=` | Passed: `{1}`, `Refining.search` exhaustive | ″ |
| C2 shared choice × `=:=` × guard | Passed: `{1}` (unshared would also give `0`) | ″ |
| C3 cut operand in both orders | Passed: at fuel 0 both orders report a narrowing cut, not exhaustive; at fuel 1 both are exhaustive | ″ |
| C4 closure capturing a free variable | Passed: `{1}`, and it has evidence | ″ |
| C5 tier 2 × shared variable × guard | Passed. With a coin: `{1}`, exhaustive. With `free`: `{1}`, but with a narrowing cut at every fuel (K5, K7) | ″ |
| C6 mutual pair under `=:=` | Passed: `{2, 3}`, `Refining.search` exhaustive | ″ |
| C7 low-fuel failure | Passed: fuel 1 gives no answer and is not exhaustive; fuel 8 gives `{2}` | ″ |
| C8 no evidence | Pinned: `e2b.R` and `c5.R` don't exist, `searchAt` runs both, and `#logic_evidence` gives the reason | ″ |

## 2. Design findings

1. **Transport (J1) works and is cheap. The shape table that picks the reference is the weak point.** Each connected type costs a few dozen generated declarations. Every law comes from the reference by `rfl` or by one round-trip rewrite. Examples: the generated `Unify` is the reference's on `toRef` (`unify_eq`, by `rfl`), and the generated `sem` is `(N.L.sem σ x.toRef).map ofVal` by `rfl`. The table that matches a generated type against reference shapes has only two entries, though. Every other first-order type can be searched (I6), but it has no proofs. **Proposal:** add to DESIGN an explicit `@[logic_ref]` attribute naming the reference, as the next step. In the longer term, use one universal term type whose laws are proved once (section 5).
2. **A native `Good` is not needed.** The brief asked for native `Approx` and `Good`. `Approx` is needed, because the per-unit monotonicity proofs induct on it. Goodness of a generated program follows from the reference goodness lemmas through `toRef` (`sumTwo_good`), so no native `Good` was generated. **Proposal:** drop "native `Good`" from J1.
3. **The operators had to be scoped to logic declarations.** `=:=` and `&>` were first global tokens: Lean's scoped tokens don't exist at parse time, so a scoped `syntax` can't be used inside the declaration that turns it on. That reserved the operators for all importers. Tim chose to scope them to `@[logic]` declarations. A `@[command_parser]` that sees the `logic` attribute re-parses the declaration under a synthesized `open scoped Logic.Surface` (PR 32). Another library's global `=:=` keeps its meaning everywhere else (`Tests/Operators.lean`). **Proposal:** record this in DESIGN, in the surface section.
4. **J5's "reject instance arguments" was too strong. A plain "leave implicit arguments to elaboration" was unsound.** Codex found two silent changes of meaning in the first version: a non-default instance (`@HMul.hMul N N N zeroMul`) and an implicit value the types don't determine (`pickI (b := false)`). Rebuilding the call from the name re-elaborated both differently. The rule now is: re-elaborate the callee the way the generated call will (`rebuiltMismatch`). Accept the call when every implicit and instance argument comes out definitionally equal to the source's, and refuse it otherwise. Default instances, such as `x * y` with the global `HMul N N N`, therefore work. **Proposal:** replace J5's rejection rule with this one.
5. **Rigid callees must be audit boundaries.** `Nat.gcd` depends on `propext`, so the axiom-free rule G3 rejected every generated definition that calls it rigidly. Tier 2 means "run the plain function", and generated code doesn't prove anything about that function. The audit now stops at functions recorded in `rigidCalleeExt` (CHECKS.md).
6. **`Embed` has one class, but its `outParam` collided.** `KicsLean.Embed Nat KicsLean.N.L` and the generated `Embed N N.L` both have an `outParam`. The generated instance has priority high, and `embed_toRef` links it to the reference.
7. **The cost of evidence grows with body size, and it can hit the heartbeat limit.** `e2b` combines two guards over the alias and the forwarding function. Its evidence takes more than the default 200,000 heartbeats, even though each half alone is proved quickly; `e2c` succeeds with 1,000,000. The failure is safe: the unit has no `R`, and the reason is recorded. While testing this, the recorded reason was found to print as "invalid MessageData.lazy" because it was rendered without context; that is fixed in `emitEvidence`. **Proposal:** the head-directed tactic should prove each guard or call separately and compose the results, rather than running one `solve_by_elim` over the whole body.
8. **A tier 2 call on a free variable is never exhaustive.** C5 confirms K5/K7 through the real search: the answer is found, but every round has a narrowing cut, so `Refining.search` never stops early and no negative conclusion is possible. This is intended, but users should be told. Q15 recipes or D9 natives don't change it; only a tier 1 lift does.
9. **`rigidDec` can't be reached from the surface.** Decidable preconditions need a proof argument, which the surface has no way to write. Calls with explicit proof arguments are refused with a message.
10. **Search answers carry non-empty decision maps** even when the value is ground: the milestone's answers fully decide `x` and `y`. Witness valuations are built with `Valuation.ofRoots` per value and checked by `decide +kernel`.
11. **Ground witnesses must share.** The first version of I8 expanded the recipe graph into a tree, which is exponential for types with repeated field types (Codex). Shared types are now `let`-bound, and a 30-level chain is declared at once. Codex also found that admissibility instantiated every constructor universe with zero, which gave an ill-typed witness for a field `U.{1}`; the reached type's universes are now used.

## 3. Kernel timings

Measured on the cloud container, one core, Lean 4.25.0.

| Check | Fuel | Time |
| --- | --- | --- |
| T2 `search_result` (`decide +kernel`: exhaustive, per-round counts, three answers with witnesses) | 8 rounds; per-round fuel 1, 2, 4 | about 0.1 s kernel type checking |
| `Tests/Milestone.lean` as a whole (T1–T5, mutant, axioms) | 8 and 2 | 1.7 s |
| Evidence for a two-clause `add` (all units, `solve_by_elim`) | n/a | about 0.1 s of tactic time; the whole file with imports is 3.5 s |
| `Tests/Evidence.lean` (V1–V4) | 8 | 3.2 s |
| `Tests/Combinations.lean` (with `e2b` timing out and `e2c` at 1,000,000 heartbeats) | 0–8 | 28 s, mostly `e2b` and `e2c` |

## 4. Choices made that the brief didn't fix

- **File names.** `Cleap/Meta/Proofs.lean` became `Evidence.lean`. `Cleap/Tests/EndToEnd.lean` became `Milestone.lean`. `Cleap/Tests/Search.lean` became `SearchDiff.lean` (I6) and `Combinations.lean` (E1, E2, C1–C8).
- **The J4 lemmas** are in `Cleap/PreludeProofs.lean`, not in `Cleap/Prelude.lean`. `Prelude` is in the audit's axiom-free list, and the lemmas use `propext`. `Supply.Below t s` ("`t` was split from `s`") states disjointness for every ID below a site, not only for the site's own ID.
- **Unconnected types** get a generated `resolve`/`probe` and `Normalize` with no laws (I6), so that `searchAt` runs them.
- **Tier 2 partial applications** become function values over the missing arguments. At most three value arguments are allowed, as in the combinators.
- **`#logic_witness T`** declares `T.groundWitness` only on request, and `free` keeps its conservative rejection (J6).
- **Operators**: see finding 2.3 (Tim's decision).

## 5. Recommendations

**D9, native numbers.** Literals are refused now (`OfNat.ofNat`, RK6). Recommended order:
1. For a Peano-shaped connected type, lift a literal `k` as `embed (n k)`. This is sound by `embed_toRef`, and it needs no new runtime.
2. For `Nat` itself, add one reference type `KicsLean.NatL` with a literal node and narrowing by `zero`/`succ` on demand. Prove its unifier and goodness laws once, by hand, as for `N.L`, then connect `Nat` to it through the shape table or `@[logic_ref]`.
3. Rigid arithmetic (`Nat.add`, `Nat.gcd`) already works through tier 2 on known arguments (RK1). Keep it rigid until (2) exists.

**Lists and pairs with proofs.** Hand-written multi-field unifier proofs are the bottleneck: one constructor with two fields doubles the cases of `Agrees`, `Completes` and goodness. Recommended:
1. Prove the laws once for a universal first-order term type `Term := app (c : Nat) (args : List Term)`, plus holes and choices, with unification over argument lists. The untyped `gsem` of `KicsLean/Equality.lean` is already this shape.
2. Generate `toRef : T.L → Term` for every first-order lifted type, and transport as now. The shape table and `@[logic_ref]` both disappear, and `List`, `Prod` and user structures connect uniformly.
3. Keep `N.L` and `Bool.L` as fast special cases, linked to `Term` by an iso, so that the existing proofs stay.

**Proposed DESIGN.md changes** (not made):
- surface: operators scoped to logic declarations;
- D20/J5: the implicit-argument rule of finding 2.4;
- D22: rigid callees as audit boundaries;
- J1: no native `Good`; `@[logic_ref]` next, a universal term type later;
- Q15: recipes recorded, with shared field types `let`-bound.
