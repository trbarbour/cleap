# I17B — Prove conservativity of the well-founded recursion interface

23 December 2026 · Task for Claude Code · [L13 and D29](DESIGN.md) · [I17](TASK-I17.md) · [Stage A report](reports/REPORT-I17.md)

## Decision and limits of discretion

Establish exactly which uses of Lean 4.37.1 well-founded recursion in CLeaP can be eliminated in favour of constructive recursion. Work on an isolated candidate build. Keep the production pin at 4.36.0 and its checks intact. Submit the proof, replay tooling, tests and evidence for review before proposing a separate production switch.

**The standard of evidence is fixed.** Choose the implementation techniques. Do not choose a weaker guarantee, add an exception, stop the dependency walk, remove roots, reclassify code as proof, change a claim or replace a failing test with an easier one. Neither build cost nor a successful port authorises such a change. If an obligation fails, preserve the failing case, finish independent work and report it as open to Tim. Only Tim can approve a change of scope or adoption of the result. This instruction takes precedence over general latitude in the port briefs.

## What to prove

Let T be the named Lean kernel rules with the 4.36-style elimination of accessibility into data and at most `propext` and `Quot.sound` as axioms. Record the exact checker version, options and any stricter per-root budget. Let R extend T with a fresh recursion operator and its propositional equation. For a well-founded relation r, family C and dependent step F, the contract is

```text
f : ∀ x, C x
f x = F x (fun y (_ : r y x) => f y)
```

Prove that R is conservative over T for sentences in T's language. For statements mentioning the new symbols give the explicit interpretation into T. Separately show which actual stock proofs admit this interpretation. This says nothing about eliminating arbitrary uses of Choice from Lean.

### 1. Construct the model and prove uniqueness

* Compare [4.36.0](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/WF.lean) and [4.37.1](https://github.com/leanprover/lean4/blob/v4.37.1/src/Init/WF.lean). Implement the reference by induction on `Acc` without using stock `fix`. Prove the equation. Cover the actual universe parameters, dependent motives, relation and proof arguments. Audit the types and bodies of the reference and its laws.
* Formalise uniqueness for **arbitrary** solutions satisfying the equation. By well-founded induction the solutions agree at every predecessor. Apply dependent function extensionality over both arguments and congruence of F. Audit this theorem independently of the stock implementation.
* Instantiate separately with stock `WellFounded.fix_eq` and the reference law. Report the stock comparison's actual axioms. Its equality proof can depend on Choice. Never import that proof into the constructive realisation. Explain why equality of outputs alone cannot certify a client's proof term.
* Inventory the actual declarations used, including `fixF`, equation lemmas, `WellFounded.recursion` and `Acc.rec'` variants if reached. Give each required extra interface symbol a typed realisation and prove each law, or report it unsupported. A shared namespace grants no permission.

### 2. Justify substitution

Give a checkable derivation of the interpretation. One direct Lean formulation is to quantify a client over the operator and its equation, then instantiate it with the reference pair. Demonstrate this on a dependent client. Explain the general substitution argument for well-typed derivations, including contexts, types, bodies and conversion. Constants of T remain fixed. An original-language conclusion is therefore unchanged. A conclusion containing recursion is translated throughout, including definitions in its statement.

Distinguish this argument from a formalisation of the entire Lean kernel metatheory. A client might unfold a stock body by definitional equality. For example, a proof by `rfl` exposing the choice expression behind `fixF` need not survive replacement. A dependency path through the expected name cannot establish interface use. Check actual substitutions below.

### 3. Reconstruct the audited proofs

1. Freeze a candidate source revision and toolchain. Run the full stock provenance audit with failures visible. Reconcile its root inventory against I17 and D29. Enumerate all affected roots and all paths to forbidden assumptions, including types, hidden bodies, generated auxiliaries, instances, recursors and termination proofs. A graph with predecessor links suffices. Handle cycles without caching incomplete results.
2. Start with one affected `omega` proof, then a real CLeaP theorem and generated evidence. Scale to **every affected audited proof** on the same revision. Translate the elaborated dependency closure in dependency order, handling mutual groups together. Substitute only the reviewed interface declarations. Keep client arguments, including F and its proofs, under audit. Do not rewrite arbitrary occurrences of `Classical.choice`.
3. Recheck translated declarations in an isolated kernel environment with no unchecked imports or placeholders. Verify each type against the mechanical translation of its original type. Preserve universes, indices and sharing of declaration identities. Record the mapping and verify that unchanged dependencies really are unchanged. Provide an independently reproducible check of the mapping so a bug cannot silently replace the conclusion. Reject unresolved constants, unavailable bodies or unsupported conversions.
4. Recompute transitive axioms from the checked reconstruction. Enforce the original budget per root. Reject independent classical paths even if a second path is eliminable. Keep the original stock report intact. Rebuilding sources on 4.36 alone cannot show what happened to the 4.37 proof terms.
5. Keep generated computations, executable witnesses, structural checks, rigid boundaries and axiom-free pins under their existing rules on the stock build. A proof reconstruction never clears a computational violation.

## Required controls

| Case | Expected result |
| --- | --- |
| Unaffected constructive proof | Same statement and original budget |
| Dependent recursion, affected arithmetic proof and generated evidence | Stock path visible, translated statement and proof checked |
| Direct Choice alongside an accepted path, or hidden in F, an instance or a type | Refused even if another path succeeds |
| Client exposing the stock choice expression, or an unmodelled law | Refused unless separately justified through the approved interface |
| Altered conclusion, missing root, missing body, stale toolchain or changed interface | No certificate accepted |
| Generated computation reaching the restricted recursion primitive | Existing refusal preserved |

Exercise negative cases in isolated fixtures. Demonstrate that a deliberate mutation triggers the intended check. Recheck certificates when the source closure, toolchain, interface, translator or policy changes. If a later kernel restricts `Acc` elimination, revisit the target theory explicitly.

## Deliverables and decision

Submit versioned Lean proofs, replay and verification commands, regression fixtures, and a report in `doc/reports/REPORT-I17B.md` with a trace in `doc/trace/I17B.md`. Record hashes, trusted components, per-root stock and reconstructed assumptions, coverage totals, failures, runtime and memory. Include one end-to-end example a reviewer can reproduce from a clean checkout.

Report three verdicts separately — abstract conservativity, reconstruction coverage and production eligibility. Partial reconstruction supports only the named successes. Missing evidence blocks adoption. Preserve [the port checks](TASK-LEAN-4.37.1.md) and propose how CI will reject stale or missing evidence. Leave the production decision to Tim even if every check succeeds.

## Follow-up

[I17C](TASK-I17C.md) investigates the restricted recursor in Lean 4.38 and prepares a [standalone demonstration for maintainers](NOTE-WF-UPSTREAM.md). Its cross-version experiments are separate from the 4.37.1 acceptance criteria above.
