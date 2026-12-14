# Report: prototype step T2, the tier 2 rigid lift

14 December 2026. Brief: `doc/TASK-T2.md`. Code: `KicsLean/Rigid.lean`, `KicsLean/RigidProofs.lean`, `KicsLean/RigidTests.lean`.

## 1. Status

| Criterion | Status |
| --- | --- |
| `lake build --wfail` succeeds; all tests run in the build | Met |
| No forbidden keywords; every definition in `Rigid.lean` structural (R6) and axiom-free (R8) | Met: `check-forbidden.sh` clean, `lake test` reports no violations, with `KicsLean.Rigid` added to the audit's default axiom-free list |
| A1–A5 for `rigid1`, `rigid2` at `N.L` and `Bool.L`; A6 for `ignore` and `first` | Met (table below) |
| K1–K10 pass | Met, plus eight further checks |
| Only new files, plus import lines, the audit entry and the `CHECKS.md` row | Met. `doc/TRACE.md` also gains a section 7, as the project's standing traceability rule asks |
| `REPORT-T2.md` written | This file |

### Theorems

All are proved, without hypotheses beyond those listed. The theorems are generic: they hold for every argument type with a `KnownLaws` instance and every result type with `MonoTarget`, `SemTarget`, `ScopeShape` and `EmbedLaws` instances. Instances exist for `N.L` and `Bool.L`, as both argument and result types. Examples at the end of `RigidProofs.lean` instantiate them at the required types, with the existing `N.L.Good`, `Bool.L.Scoped`, `N.L.sem` and so on.

| Id | Theorems | Hypotheses |
| --- | --- | --- |
| A1 | `rigid1_embed`, `rigid2_embed`, `rigidDec_embed_pos`, `rigidDec_embed_neg` (false obligation gives `fail`), `rigidDec2_embed_pos/neg` | none; every fuel `n` |
| A2 | `rigid1_mono`, `rigid2_mono`, `rigidDec_mono`, `rigidDec2_mono` | `n ≤ m`, `x ⊑ x'` (and `y ⊑ y'`) |
| A3 | `rigid1_good`, `rigid2_good`, `rigidDec_good`; `rigid1_scoped`, `rigid2_scoped`, `rigidDec_scoped`; general form `rigid*_sw` for any guard condition that grows with the scope | arguments `Good` (or `Scoped`) in `Γ` |
| A4 | `rigid1_sound`, `rigid2_sound`, `rigidDec_sound`, `rigidDec2_sound` | `Coherent σ` |
| A5 | `rigid1_complete`, `rigid2_complete`, `rigidDec_complete`, `rigidDec2_complete` | `Coherent σ`, `sem σ x = value a`, `need σ x ≤ n` |
| A6 | `ignore_subset` (any argument type), `first_subset` (same fuel, same valuation); general form `rigid1_subset` | `Coherent σ`; for the general form, the tier 1 lift's completeness under valuations as hypothesis |

Axioms: the definitions use none. The generic theorems use none; the per-type laws use `propext`, `Quot.sound` and `Classical.choice` (from `simp` and `omega`). Of the originals called in the tests, `Nat.gcd` brings `propext` (K2 depends on it); division, subtraction and `List.head` bring none.

## 2. Design findings

1. **"Answers are a subset of what tier 1 would give" holds in the denotation, not per fuel level.** A4 gives, for every answer `v` of a rigid lift under `σ`, a value `a` of the argument with `v = f a`. Any tier 1 lift that is complete under valuations (`sem σ x = value a` implies `sem σ (g m x) = value (f a)` for some `m`) then has `v` too: that is `rigid1_subset`. So the design's claim reduces to the tier 1 adequacy theorem of D22, stated under valuations rather than decision maps; it is not a property of the rigid lift alone. For `ignore` and `first` it even holds at the same fuel, but that is not general: a tier 1 lift that walks an argument at successive fuel levels (for example a matcher on the result of another lifted call, as `isZeroSum`) can need more fuel than `known` does for the same value. **Proposal for DESIGN:** state the subset claim over `answers`, conditional on the tier 1 lift's adequacy under valuations, and say that per-round answer sets need not be nested.

2. **A rigid lift on an unbound argument of an infinite type is never exhaustive.** K7 shows it for `fun _ => 1`; K3 for `gcd`. The tier 1 analogue of K3, `x + y =:= 2` with `add.L`, is exhaustive from fuel 3 (10 nodes, 3 answers); the same query with `rigid2 (· + ·)` enumerates the whole grid, never finishes, and sets `narrowingCut` at every fuel (section 4). So C5's early stop never fires for such programs, and `search` must run to its fuel bound. This is inherent in R6 and should be stated in DESIGN next to the tier table, because it is the visible cost of tier 2 when users pass free variables to library functions.

3. **How fuel should be shared.** R5 (the caller's current level) works and composes: A2 is argument-monotone in the same form as tier 1, so a tier 1 caller's monotonicity proof uses it unchanged (K10). Inside `known`, one level is used per constructor of a hole's value, and fields of a constructor that is already there are made known at the current level. So the fuel needed is the depth of the ground term along `σ`'s branches (`need`): `a + 1` for an `N.L` hole valued `a`, 1 for `Bool.L`, two levels for a hole of a pair of colours (the pair, then its components; see the extra checks). A separate fuel for `known` would break the simple statement of A5 and the composition of A2 with tier 1 callers, so I recommend keeping R5.

4. **The A5 bound must follow `σ`'s branches.** The brief's "largest depth of a ground term `σ` assigns to a hole of `x`" would count holes in branches `σ` does not take, which can be arbitrarily deep and are irrelevant. `need σ x` takes the branch `choose σ` picks at every choice and ignores the rest. It agrees with the brief on a single hole.

5. **Goodness of `rigid2` needs weakening, which the existing modules lack.** The continuation of the first argument runs under the scope extended by that argument's choices, so the second argument, good in `Γ`, must be good in every larger scope. `Completeness.lean` has no weakening lemma for `Good`. I defined `N.L.SW Gc` and `Bool.L.SW Gc` ("scoped with" a guard condition `Gc`), proved `Good = SW GuardOK` and `Scoped = SW Constraint.Scoped`, and proved weakening once for any `Gc` that grows with the scope (`GuardOK.mono`, `Constraint.scoped_mono`). **Proposal for step 2d or later:** define `Good` and `Scoped` as the two instances of one inductive, which halves the per-type proofs, and add weakening to `Completeness.lean`.

6. **The continuation's goodness must hold in every larger scope**, not only in `Γ`: `known_sw` takes `∀ Γ' ⊇ Γ, ∀ a, SW Γ' (κ a)`. Constant results (`embed`) satisfy it trivially; it is what lets `rigid2` and `rigid3` nest.

7. **Reporting duplicates.** K7 reports the answer 1 once per enumerated value of the free argument, because D23 deduplicates by decision path, not by value, and each path decides the hole differently. This is consistent with D23, but users will see `n` copies of the same answer. Worth a sentence in DESIGN, Search.

8. **Sharing and pull-tabbing need no extra work.** `known` keeps every `choice` with its ID and arities (K9, by `rfl`), so a shared argument is decided once (K8: `x + x` on a shared coin gives 0, 2).

9. **R1 says hole at fuel 0 gives `narrow i (fun _ => cut)`.** Implemented as stated: the result at fuel 0 is a choice of cuts, not `cut` itself. A2 and A5 are stated for this; nothing depended on the difference.

10. **Classes and laws are split by module.** The classes `Known` and `Embed` and all instances are in `Rigid.lean`, which must be axiom-free (R8); the law classes (`KnownLaws`, `EmbedLaws`, `MonoTarget`, `SemTarget`, `ScopeShape`, `GoodScoped`, `FuelNeed`) and their instances, whose fields are proofs, are in `RigidProofs.lean`.

### Out of scope, noted (D21)

- **Subtypes `{x // p x}`** need nothing new from `Known`: an instance `Known L {a : P // p a}` given `Known L P` and `DecidablePred p` is `known n x (fun a => if h : p a then κ ⟨a, h⟩ else fail)`, which is R4 moved into the instance. Its laws follow from the carrier's, plus one `dif` case.
- **Structures with Prop fields:** the same, with one decision per Prop field after all data fields are known.
- **`Fin n`:** as a subtype of `Nat` with `a < n`, the above works for a known `n` with the unary `N.L`; the design's integer variable with bound atoms needs D9's native numbers and a theory, so it belongs in step 5.

### Missing from the existing modules, defined in mine

`Good`/`Scoped` weakening and scope inclusion (finding 5); `choose_some`, `choose_of`; decode inversion for `N.L`; `Color.L.ofColor`. Nothing in the other modules was edited.

## 3. Choices made

| Choice | Why |
| --- | --- |
| `knownG` takes the next level `k : L → (P → R) → R`, as the `.G` bodies in `Lifted.lean` do; lists and pairs also take the current fuel, for their fields | The fuel pattern of R1, with the inner recursion structural on the term |
| Fields of a constructor are made known at the current level, left to right | R1 ("field by field"), R5; fuel is spent only on narrowing |
| `rigid3` and `rigidDec2` added | R3 asks for "two and three arguments"; R4 for two-argument preconditions |
| Laws as a class `KnownLaws` with five fields, quantified over the result type | The brief prefers one generic proof; result facts as small classes so that `N.L` and `Bool.L` results share it |
| `need` as a class `FuelNeed`, separate from `KnownLaws` | `KnownLaws` is a `Prop` class and cannot carry data |
| A6 for `ignore` stated for any argument type | It costs nothing and shows strictness in the argument type is irrelevant |
| A6 for `first` at element type `N.L`, same fuel and valuation | The brief names this instance; the proof needs only a weak soundness lemma for lists (`List.L.known_weak`), not a full `KnownLaws` instance for lists |
| Tests define their own helpers rather than importing `Tests.lean` | Step 2d edits `Tests.lean` in parallel |

## 4. Cost

Node counts of one `searchAt` round (`Result.nodes`):

| Query | Fuel 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- |
| K2 `rigid2 gcd (coin, 6)` | 3 | 3 | 3 | 3 | |
| K3 `gcd x y =:= 2`, rigid (answers) | 9 (0) | 19 (0) | 33 (3) | 51 (3) | |
| `x + y =:= 2`, rigid `(· + ·)` (answers) | 9 (0) | 19 (1) | 33 (3) | 51 (3) | 73 (3) |
| `x + y =:= 2`, tier 1 `add.L` (answers, exhaustive?) | 6 (1, no) | 9 (2, no) | 10 (3, yes) | 10 (3, yes) | 10 (3, yes) |
| K8 `rigid2 (+) x x` / tier 1 `double coin` | 3 / 3 | 3 / 3 | 3 / 3 | 3 / 3 | |

`gcd` has no tier 1 equivalent (it is well-founded). On a single argument, `rigid1 Nat.succ free` and `add.L free 1` visit the same nodes (9, 13, 19 at fuel 3, 5, 8): making one argument known costs what narrowing it costs. The difference appears with several free arguments, where the rigid lift enumerates their product while tier 1 fails early (finding 2).

**Should `known` be lazier?** Yes, as a separate tier. A "demand-limited" rigid lift would make an argument known only to the depth the function inspects, e.g. to weak head normal form for a function that matches only on the outer constructor. That is no longer tier 2 as defined: it needs a per-function demand signature, which for well-founded functions can't be read off the definition and would have to be declared and trusted, or checked by a proof that the function factors through the truncation. I propose it only as a later optimisation, with the declaration checked by such a proof; R6's simple semantics should stay the default.

## 5. Recommendations for step 3i

- **Per lifted type** the generator emits: `T.L.knownG` and `T.L.known` (one alternative per constructor making its fields known left to right at the current level; the five extra constructors exactly as in `Rigid.lean`), `Known T.L T`, an `embed` function by structural recursion and `Embed T T.L`. The law instances (`KnownLaws`, `EmbedLaws`, `MonoTarget`, `SemTarget`, `ScopeShape`, `GoodScoped`, `FuelNeed`) are uniform enough to generate with fixed tactic scripts: the `N.L` and `Bool.L` proofs differ only in the constructor cases.
- **Per declared or defaulted tier 2 function** `f : A₁ → … → Aₖ → B`: `f.L := fun n x₁ … xₖ => rigidK f n x₁ … xₖ`, with `rigidDec`-style continuations for Prop arguments, whose `Decidable` instances are synthesised at generation time; the function is rejected (tier 3) if synthesis fails or if `B` has no `Embed`. The A1–A5 lemmas are instances of the generic theorems, so the generator only states them.
- **A call from tier 1 code** to a tier 2 function is `f.L n x₁ … xₖ`, with `n` the caller's current level (R5), exactly like a call to a tier 1 function. The caller's monotonicity and goodness proofs use `rigid*_mono` and `rigid*_good` as they use a tier 1 callee's lemmas.
- The generator should warn when a tier 2 function is applied to a `free` variable of an infinite type, since the enclosing search can then never be exhaustive (finding 2).
