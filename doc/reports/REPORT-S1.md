# Report: step S1 (independent source rules)

15 December 2026 · brief: `doc/TASK-S1.md` · code: `Cleap/Source/` (Lake library `CleapSource`)

The first-order core now has a meaning of its own. It is stated without the lifter, lifted types, decision maps or search. All five parts of the brief are done, in its order: syntax, judgement, the seven examples, stability, and the two negative controls. Every headline theorem uses at most `propext` and `Quot.sound`, so L13's target is met in this layer from the start. Nothing in `CleapSource` imports `KicsLean` or `Cleap`, and CI checks that direction.

## 1. Status

### Acceptance criteria

| Criterion | Status | Evidence |
| --- | --- | --- |
| `lake build --wfail` succeeds; all checks pass, including the new dependency check | Met | Full build, 137 jobs, no warnings; `scripts/test-checks.sh`, `check-forbidden.sh`, `check-compat.sh`, `check-source-deps.sh` pass locally |
| E1–E7, R1–R3, N1, N2 proved, axioms pinned | Met | Section 1.2; `Cleap/Source/Axioms.lean` (`#guard_msgs`, so any new axiom fails the build) |
| Nothing in `CleapSource` imports the runtime or the generator | Met | `scripts/check-source-deps.sh` (check CS1), with fixture test D1 and real-tree test D2 |
| Only new files, plus CI wiring and one `CHECKS.md` row | Met, with one extra word | See choice C8: `CleapSource` was added to `defaultTargets`, so that the build covers it |
| `doc/TRACE.md` section 15 names L15 and D34 | Met | `doc/TRACE.md` §15 |
| This report | Met | |

### Theorems

All are in namespace `Cleap.Source`. "None" means the theorem depends on no axioms.

| Id | Statement | Declaration | Axioms (pinned) |
| --- | --- | --- | --- |
| E1 | `let x := coin; (x, x)` observes exactly `(0,0)`, `(1,1)` | `Examples.e1_obs` | `propext` |
| E2 | `(coin, coin)` observes all four pairs | `Examples.e2_obs`, `Examples.e2_obs_four` | `propext` |
| E3 | `let x := failed; zero` observes exactly `zero` | `Examples.e3_obs` | `propext` |
| E4 | `let x := failed; x` observes nothing | `Examples.e4_obs` | none |
| E5 | `fst (zero, failed)` observes exactly `zero` | `Examples.e5_obs` | `propext` |
| E6 | `let p := (coin, failed); (fst p, fst p)` observes exactly the diagonal | `Examples.e6_obs` | `propext` |
| E7 | `let x := coin; let x := one; x` observes exactly `one` | `Examples.e7_obs` | `propext` |
| R1 | Weakening by an unused binding, both ways; an unused `let` is invisible | `Derives.weaken_iff`, `Derives.let_unused_iff` | `propext`, `Quot.sound` |
| R2 | Any renaming (a context morphism, contraction included) preserves `Derives` both ways, against agreeing environments | `Derives.rename_iff` | `propext`, `Quot.sound` |
| R3 | If `e` derives `v` and `v' ⊑ v`, then `e` derives `v'` | `Derives.mono` | `propext` |
| N1 | Under an eager `let`, E3 has no observation | `eager_e3_no_obs`, `eager_disagrees_on_e3` | none, `propext` |
| N2 | Under substitution, E1 admits `(0, 1)` | `subst_e1_admits_01`, `subst_disagrees_on_e1` | none, `propext` |
| E1b, E2b | Extra, for S2: E1 and E2 at type `bit`, through an equality test (section 5) | `Examples.e1b_obs`, `Examples.e2b_obs`, `subst_disagrees_on_e1b` | `propext` |

Every example is an `iff` over the full value type, so both inclusions are proved. The checker the brief allows was not needed and was not written. No theorem rests on running code.

`Quot.sound` enters R1 and R2 only through `funext`, which `simp` uses to rewrite under the existential binders of the inversion equations. It could be removed by chaining the `iff`s by hand. That is not needed, since `Quot.sound` is within L13's target.

## 2. Design findings

1. **E7 is trivially true with intrinsic scoping, so capture must be tested where names become indices.** With de Bruijn indices, capture can't even be written: `let x := coin; let x := one; x` is `let coin (let one #0)`, and E7 holds by construction. The real risk of capture is in elaborating surface names into this syntax, or in the generator's handling of names. That boundary doesn't exist yet. S2, or whatever first elaborates surface syntax into `Tm`, needs its own capture test. The brief allowed either representation (S1b). The choice is right for the semantics, but it moves the test rather than discharging it.

2. **The source semantics is set-valued, while the existing differential tests compare multisets.** `Derives` says which observations exist, not how often they arise. `Cleap/Tests/SearchDiff.lean` (I6) compares answer *multisets*, and L18 ("Explicit observations") asks which observations an interface exposes. If multiplicity is meant to be observable, the source layer needs derivation counting, or a separate statement that multiplicity is not an observation. I recommend the second for now: L18 should say that answer multiplicity is operational, and is not checked against the source.

3. **L6 is operational and can't be stated in this layer.** "A choice nobody inspects never branches" concerns how much branching the search does, not which answers it finds. The source layer can say only the extensional half: an unused `let`, even of a choice or a failure, contributes nothing (`Derives.let_unused_iff`). If L6 needs a check, it belongs to S2 or F1, for example as a node count in the target.

4. **The source has no failure value, but the lifted order does.** In the source, `failed` derives only `⊥`, so "undemanded" and "failed" are the same approximation. The design's lifted order (DESIGN, "The denotation") keeps `fail` apart: `cut` is below everything, and `fail` is only below `fail`. That is harmless for total observations, which is what S1 and the S2 obligations compare. But an S2 statement about approximations, rather than observations, must map *both* `cut` and `fail` to `⊥`. It is a lossy decoding, and should be named as such in S2.

5. **"Strict evaluation doesn't change the meaning" is now a checkable obligation, not a remark.** The DESIGN section claims that lifted answer sets agree with Curry's lazy semantics on the first-order total fragment, because failure is a value. `Derives` is that lazy semantics, and N1 shows that the eager reading differs on E3. So S2 should pair E3 and E5 with the generated code, and not only E1 and E2. The same section says tier 2 lifts are strict in every argument (D20). `DerivesEager`'s `let` rule is exactly the source rule that tier 2 needs, so ADOPTION's "keep tier 2 grounding as a separate source rule" can start from it.

6. **The brief's own vocabulary is forbidden by check C1.** `scripts/check-forbidden.sh` rejects the word "partial" anywhere in `Cleap/*.lean`, comments included. The brief, ADOPTION and DESIGN all say "partial values". The code says **approximate values** throughout. I suggest that the design use the same term, so that documents and code agree and grep finds both.

7. **S1d's "non-bottom" side condition on choice is redundant.** S1d says a choice takes a *non-bottom* observation from one arm. Since every expression derives `⊥` anyway (rule `bot`), the side condition removes duplicate derivations but no derivable judgement. It is left out, which saves one case in every proof (choice C3).

8. **S1d leaves the projection's demand on the other field unspecified.** "Pairs demand their fields independently", and `fst` should demand only its field. The rule is `Derives ρ e (pair v ⊥) → Derives ρ (fst e) v`: the other field is not demanded at all. By R3 this is equivalent to allowing any `pair v w` with `v ≠ ⊥`. With `v = ⊥` it is not, since `fst failed` must still derive `⊥` without a pair. The minimal form makes E5 a one-line proof. `snd` is symmetric. S1a allowed `fst`/`snd` or case on a pair; I chose `fst`/`snd`.

9. **The brief places the D1 fixture "under `Cleap/Source/`".** Taken literally, the fixture would be built by the library's glob, and `CleapSource` would then import `KicsLean`, which is the very violation under test. The fixture is a mirrored tree, `scripts/fixtures/source-deps-bad/Cleap/Source/UsesRuntime.lean`. The script takes the tree root as an argument. No Lake library covers that path.

No disagreement was found between the brief and DESIGN on the semantics itself. The S1 rows of ADOPTION ("Variable uses may observe compatible parts of that same approximation") match the variable rule `v ⊑ ρ x` exactly: `(x, x)` can derive `(zero, ⊥)` under `x ↦ zero`.

## 3. Choices made

**C1. Binding: intrinsic de Bruijn indices (S1b), not raw syntax with a lookup judgement.** Debate: raw names would make E7 a real capture test and would read closer to the surface language. But every theorem would then carry a well-scopedness and typing hypothesis, and lookup would be partial (it has no answer for an unbound name). Intrinsic `Var Γ a` makes ill-scoped and ill-typed terms unrepresentable, which catches errors at compile time. `Env.get` is total, and renaming is a plain function between contexts. The cost is finding 1: capture is tested elsewhere.

**C2. Values: `Val : Ty → Type`, typed approximate values, with `Le` as an inductive order and `Total` as an inductive predicate.** The alternative was untyped CRWL constructor terms with a separate typing judgement. Typed values rule out an ill-typed pair at compile time, and their inversion is dependent pattern matching that Lean handles directly. `Le` is reflexive, transitive and antisymmetric, and every total value is maximal (`Total.le_eq`). That lemma is what every "exactly" direction of E1–E7 uses.

**C3. The judgement: one inductive `Derives` with twelve rules, and inversion equations for each term former.** The examples and R2 never inspect a derivation tree. They rewrite with `Derives.var_iff`, `let_iff`, `pair_iff` and the rest. Only the inversion lemmas, R3 and N1 do case analysis on derivations. A change to a rule therefore breaks one lemma, not seven proofs. The redundant non-bottom condition on choice is dropped (finding 7).

**C4. R2 is stated for every renaming, against an agreement condition on environments.** `Env.Agree r ρ ρ'` says `ρ'.get (r a x) = ρ.get x`. The renaming need not be injective, so contraction is covered too. R2 is proved by structural induction on the term, never by induction on a derivation of a renamed term. R1 is R2 at `Ren.skip`. `let_unused_iff` restates R1 in source syntax: an unused `let` is invisible.

**C5. The controls are separate inductives, not instances of a parameterised judgement.** Parameterising `Derives` by a `let` policy would show in the types that only one rule differs. But it would make the real semantics a special case of a family, and a bug in the shared definition would then reach the controls too. Separate definitions keep each control readable and independent. The doc comments state the one difference.

**C6. N2 needs no environment.** `DerivesSubst` works on closed terms only: once `let x := e₁; e₂` is read as `e₂[e₁/x]`, no variable is ever looked up. Substitution (`Tm.subst`, `Sub.lift`, `Tm.subst0`) lives in `Syntax.lean` for this one purpose, and `e1_subst_body` checks by `rfl` that substituting into E1's body gives E2.

**C7. Module layout.** `Syntax`, `Value`, `Semantics`, `Renaming`, `Examples`, `Controls`, `Axioms`, all under `Cleap/Source/`. The library has no root module and uses `globs = ["Cleap.Source.+"]`, so every file there is built. ADOPTION suggested one module, `Cleap/Source/Core.lean`. Splitting keeps each part of the brief in its own file.

**C8. Wiring.** One `[[lean_lib]]` stanza, plus `CleapSource` in `defaultTargets`. Without that, `lake build --wfail` in CI would not build the library or run its pinned axioms. One line at the end of `scripts/test-checks.sh` runs `check-source-deps.sh --self-test` (D1 and D2). One CI step runs the check on the real tree. The `CHECKS.md` row is numbered **CS1**, not C7, so that it can't collide with the new audit checks of step A1, which edits the same table in parallel.

**C9. The dependency check is an allowlist.** A module may import `Init`, `Std`, `Lean`, or an existing `Cleap.Source` module, and nothing else. A denylist of `KicsLean` and `Cleap.Meta` would let a new library slip through. The self-test checks that the fixture is rejected *for its `KicsLean.Core` import*, so a check that fails for some unrelated reason doesn't pass the test. Imports are read with Lean's own header parser (`lean --deps-json`), not a line pattern. The first version used `sed`, and Codex's review of PR 40 showed it missed `import` followed by the module name on the next line. A second fixture, `source-deps-split`, pins that case.

## 4. Proof cost, and what the next slice needs

About 1,000 lines in seven modules. Roughly half is definitions and inversion lemmas, a third the examples, and the rest controls, renaming and pins. `CleapSource` builds in a few seconds. Once the inversion equations existed, each example took a handful of lines. Most proofs compiled on the first or second try. Intrinsic typing kept every proof free of scoping side conditions.

For the next slice, in ADOPTION's order:

- **Function clauses with structural recursion.** Add a program `P` (named first-order functions with clause bodies over their parameters) as a parameter of `Derives`, and a call rule in let-rewriting style: each argument is approximated *once*, exactly like `let`, and the body is derived under the extended environment. That is call-time choice for parameters. Recursion needs no termination argument in the semantics, because derivations are finite by definition. Structural recursion is a property of source programs that only the generator needs. The inversion-lemma style carries over unchanged. R2 becomes a statement about renaming inside bodies.
- **Free variables as logical unknowns.** `let x := free` derives with *any* approximation `u` of the type. One environment entry, shared by every use, is the "common assignment". Keep it distinct from choice (ADOPTION): choice selects between subterms, while `free` ranges over values. An answer with an unbound part then denotes all its total instances. That needs `Obs` extended from total values to approximations together with their instances, which is where L17's relation semantics enters.
- **`=:=` and guards.** Strict equality derives `success` when both sides derive the *same total* value. A guard `c &> e` derives `v` when `c` derives `success` and `e` derives `v`. The interesting examples are `let x := free; (x =:= zero) &> x` (exactly `zero`) and the shared and independent forms of E1 with a guard.

## 5. Recommendations for step S2

**Use the bit-valued forms.** Step 3i connects Peano- and two-constant-shaped types to the runtime, but not `Prod` (REPORT-3i, I1). So E1 and E2 as stated, which return pairs, would first need product connection, which overlaps step R2. This step adds `same a b`, an equality test by `caseBit`, and proves:

- E1b: `let x := coin; same x x` observes exactly `zero` (`Examples.e1b_obs`);
- E2b: `same coin coin` observes exactly `zero` and `one` (`Examples.e2b_obs`);
- under substitution, E1b admits `one` (`subst_disagrees_on_e1b`).

**Statement shape.** For a closed source term `e : Tm [] .bit` and the generated query `q` of the same program written in the surface language, with `dec` decoding the connected `bit`-shaped type:

```lean
theorem paired_e1b (v : Val .bit) :
    Obs e1b v ↔ ∃ b, b ∈ answers q.L ∧ dec b = v
```

Split it as the two obligations ADOPTION lists. Target to source: every successful instance at any fuel has a source derivation. Source to target: every source observation is reached at some fuel. State the source side purely in terms of `Obs` from `CleapSource`. The bridge module imports both sides, and `CleapSource` imports neither. E2b gets the same shape. E3 and E5 should follow (finding 5), since they test the claim that strict evaluation preserves the lazy meaning.

**The mutant.** Make a lifter variant that inlines `let`-bound variables, that is, beta-reduces the source redex. That is exactly what D27 forbids, and N2 is its source-level model. On E1b it produces a target with the answer `one`. The paired theorem must then fail, which shows that it detects lost sharing. A second mutant, a strict `let` that forces its bound expression, should fail on E3, which is the target-side image of N1.
