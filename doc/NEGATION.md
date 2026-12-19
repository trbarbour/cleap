# Open-world constructive negation (D43)

Design commitment. The following laws specify future work. The notation is mathematical and leaves surface syntax open.

A query about an open predicate asks for evidence. If the only known bird is Tweety, neither polarity of `bird Fred` need succeed. A rule that all birds have wings together with evidence that Fred has no wings *can* refute it. Adding facts preserves previous proofs so long as the assumptions remain consistent.

An inductive definition supplies more information. For example, if the only constructors of `Even` establish zero and closure under adding two, inversion refutes `Even 3`. An open collection of rules has no such exhaustion principle unless one is supplied and proved.

## Two requests for evidence

Use Timothy Barbour’s Curry representation `SuccessCN = Bool -> Success` as the model for generated relations. The argument selects the requested polarity. The implementation may specialise it into two functions. Each can produce bindings and constraints. Neither has to succeed.

Fix the assumptions and a coherent, well-typed valuation σ of the shared context (D39). Write P⁺ and P⁻ for the two evidence propositions at σ. Require `P⁻ → P⁺ → False`. The generated operations are

| Goal | Positive request | Negative request |
|---|---|---|
| P ∧ Q | P⁺ ∧ Q⁺ | P⁻ ∨ Q⁻ |
| P ∨ Q | P⁺ ∨ Q⁺ | P⁻ ∧ Q⁻ |
| ~P | P⁻ | P⁺ |

These clauses preserve disjointness. For example, either negative witness for a conjunction contradicts the corresponding projection of a positive witness. Strong negation `~` swaps requests, so both De Morgan laws and involution hold at the level of evidence. They impose no equality of search order, cost or multiplicity. The disjunction here is logical. A shared nondeterministic choice has its own scope and identity.

When neither side has evidence, the goal is undetermined. No third runtime value is needed. Under these clauses an undetermined P leaves both `P ∨ ~P` and `P ∧ ~P` undetermined, even though Lean can prove `¬ (P⁺ ∧ P⁻)`. This is a useful test of the distinction between strong and intuitionistic negation.

## What the kernel must check

Give an atomic relation a source proposition G independent of its search. Require `P⁺ → G` and `P⁻ → ¬ G`. For a defined predicate with an exact positive reading, prove `P⁺ ↔ G`. An open predicate may have only sufficient rules in either direction. For a compound goal built with strong negation, use the positive column as its evidence meaning. In particular `(~P)⁺` means P⁻. Replacing it by arbitrary proofs of `¬ G` would invalidate the polarity swap in general.

For each answer with condition C, prove that every admissible valuation satisfying C establishes the requested evidence. Keep three questions separate.

1. **Soundness.** Does every instance of the answer establish the claim? A displayed witness also needs a joint model (D41).
2. **Search coverage.** Does the search cover the specified evidence programs under their stated hypotheses and bounds?
3. **Logical completeness.** Does every proof of G imply positive evidence, or every proof of `¬ G` imply negative evidence? Register these implications separately, only when proved.

For example, given `h : ¬ (G ∧ H)`, Lean can derive `G → ¬ H`. It cannot generally select `¬ G ∨ ¬ H`. Decidability of G at each valuation suffices for that split, even before search has bound its arguments. Turning the split into negative evidence also requires the relevant completeness implications for the operands. A certified joint refutation can establish `¬ (G ∧ H)` directly. Keep that proof available without silently changing the strong dual.

An empty exhaustive positive search can refute G only with a checked implication from G to a covered success and a proof ruling out all such successes. An exhaustive run of both evidence programs with no successes establishes a gap in those programs. A cut, refusal, undecided solver or unresolved candidate can leave even that question open (D12, D40, D41). Report the distinction.

## Bindings, constraints and scope

* For `x : Nat`, the two requests for `x = 3` may both return answers, respectively `x = 3` and `x ≠ 3`. Compare their denotations on shared variables after hiding private witnesses. No shared valuation may satisfy both, even via different local allocations. Within each answer use one joint model for fields, aliases, choices, log and certificate.
* Retain a structural disequality until it can be checked or simplified. Recheck it after binding or aliasing. For decidable constructor data, inequality of two pairs splits into alternatives on the fields. Repeated fields must retain their identity. Posting `(x,x) ≠ (a,b)` and then aliasing all three variables must close every alternative.
* A solver may offer a certified complement. For an atom A and alternatives Bᵢ, prove `(∃ i, Bᵢ σ) ↔ ¬ A σ` at each admissible σ, hiding fresh local variables within their alternative. The forward implication alone permits sound partial answers. It cannot justify exhaustive coverage of the complement. Leave unsupported obligations explicit.
* Distinguish a free y in `x ≠ succ y` from a local y in `¬ (∃ y : Nat, x = succ y)`. The latter gives exactly `x = 0`. Hiding y after posting a single disequality would instead allow every x.
* For strong duals, negative evidence for an existential requires negative evidence for every instance. Negative evidence for a universal supplies a counterexample. In Lean, `¬ ∃ y, G y` is equivalent to `∀ y, ¬ G y`. Extracting a counterexample from `¬ ∀ y, G y` needs further justification. Use finite enumeration with the required decisions, induction, certified elimination or explicit residual obligations.
* Preserve outer choices across a capsule (D24). For a shared outer `c = 0 ? 1`, the constraint `c ≠ 0` selects 1. The claim that **no** execution of a fresh local coin returns 0 is false. Quantify over all admissible local alternatives when refuting existence. Never conclude it from a partial collection.

## Implementation sequence

Keep the constrained-product work and audit priorities of [PR #171](https://github.com/trbarbour/cleap/pull/171). Preserve scope, shared valuations and separate soundness and coverage claims now. No current solver needs a total complement operation. NEG1 can proceed independently. Schedule the remaining experiments after constrained product search.

| Unit | Deliverable and acceptance test |
|---|---|
| NEG1 | Formalise evidence pairs. Prove disjointness preservation, involution and both dualities. Test a predicate with neither polarity available. |
| NEG2 | Add residual structural disequality. Check repeated fields, late aliases and contradictory bindings. |
| NEG3 | Certify arithmetic complements. Distinguish an exact split from a partial refutation procedure. |
| NEG4 | Generate duals for structural relations. Prove the negative membership rule for lists and return three disequalities for nonmembership in [1, 2, 3]. |
| NEG5 | Admit explicit rules for open predicates. Test Fred with missing evidence, then with a certified refutation. |
| NEG6 | Check quantifier and capsule scope using the successor and coin examples above. Repeat with interrupted search and ensure it yields no spurious refutation. |
