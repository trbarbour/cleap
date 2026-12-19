# Task brief: step NEG2 (signed answers: the projection theorem first; the splitting lemma)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-NEG1-B7-P8-P9-V8-S9-E4.md` (its section on NEG1 and NEG2, and item 1 of its order), `doc/reports/REPORT-NEG1.md` (F1 to F6, proposals 1 to 5), `doc/NEGATION.md`, and `doc/DESIGN.md` D24, D39, D41, D43, L4, L15, L17, L22

## Goal and scope

Step NEG1 built the algebra of evidence (`KicsLean/Negation.lean`): two predicates on valuations that exclude each other at every admissible valuation, with conjunction, disjunction and strong negation. `doc/NEGATION.md` lists residual structural disequality as the second unit. Astra asks for one thing before it: **state the projection theorem first.**

An answer has private witnesses: bindings, aliases, choices, a log, a residual condition. To compare a positive answer with a negative one, they are projected to what the two share. An admissibility predicate alone can't say what two valuations share, and projecting each sign existentially can destroy disjointness.

## What was checked before this brief

On Lean 4.25.0, in a scratch file that imports nothing:

```lean
theorem hidden_bit :
    (∀ b : Bool, ¬ (b = false ∧ b = true)) ∧ ((∃ b : Bool, b = false) ∧ (∃ b : Bool, b = true))
theorem shared_local :
    (¬ ∃ x : Nat, x = 0 ∧ x = 1) ∧ ((∃ x : Nat, x = 0) ∧ (∃ x : Nat, x = 1))
theorem negComplete_and_iff (sp : p.neg → ¬ G) (sq : q.neg → ¬ H) (cp : ¬ G → p.neg) (cq : ¬ H → q.neg) :
    (¬ (G ∧ H) → (p.and q).neg) ↔ (¬ (G ∧ H) → (¬ G ∨ ¬ H))
theorem split_of_wem (w : ¬ G ∨ ¬¬ G) (r : ¬ (G ∧ H)) : ¬ G ∨ ¬ H
theorem stable_of_negComplete_not (s : p.pos → G) (c : ¬¬ G → p.not.neg) : ¬¬ G → G
```

All hold; none uses a classical axiom. So: a hidden bit with positive evidence at 0 and negative at 1 is disjoint at every full valuation and both true at the empty interface. A local shared by two conjuncts and hidden in each separately makes `x = 0` and `x = 1` jointly satisfiable. Negative completeness of a strong conjunction is equivalent to the local splitting law, given sound and negatively complete operands. A local weak excluded middle for one side suffices for the split. And negative completeness of a negation against the refutation gives stability, by soundness.

Parts, in stop order:

- **NEG2.1** The index by a predicate, with the typing context as the public form.
- **NEG2.2** The splitting lemma and the reverse polarity.
- **NEG2.3** Interfaces, agreement and the answer relation.
- **NEG2.4** The projection theorem, and its negative.
- **NEG2.5** Three binders.
- **NEG2.6** Coverage against a specification, stated; not proved for any search.

Six tasks run beside or after this one, and none shares a file with it: `doc/TASK-P10.md`, `doc/TASK-S10.md`, `doc/TASK-V9.md`, `doc/TASK-V10.md`, `doc/TASK-E5.md`, `doc/TASK-P11.md`.

You may edit `KicsLean/Negation.lean` and its tests, add modules beside it, and add them to the inventory. No search, solver, attribute, command or syntax is added or changed.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Y1 | The index | Evidence is defined over a predicate on valuations, and contradiction freedom is stated on that domain. `Evidence Γ` stays the ordinary public form, as the instance at the admissible valuations of a typing context. Restriction to more assumptions transports theorems along inclusion when the two predicates stay fixed. |
| Y2 | Growth | Adding sound rules can enlarge the evidence predicates. Old successes survive on the worlds that remain; an old search need not cover the new evidence. A coverage statement carries its assumptions and its rule set as parameters. |
| Y3 | Inhabited | A claim of a witness checks separately that the domain has a valuation. Every implication over an empty domain holds, and no statement of this step relies on that. |
| Y4 | Splitting | `negComplete_and_iff` beside `NegComplete.and`. The decision of one side is a sufficient route and stays; `split_of_wem` is another. The weak excluded middle is **not** postulated in general. `JointRefutation` stays for the case where no split is known. A proof of a disjunction in `Prop` selects no branch at run time; where a statement is to be executed it takes data, a decision for one. |
| Y5 | Polarity | Normalised for execution, with the source proposition retained for claims. Two swaps are the identity on evidence, by definition. Positive completeness against a doubly negated source asks for stability; a registry of claims is keyed by the source proposition and the sign, never by the normalised program alone. `Exact` is displayed as positive exactness. |
| Y6 | The public interface | Each query has a set of public roots `X`, with their whole subtrees (step P9's read sets), an agreement of two valuations on `X`, and a source meaning `G` that is invariant under that agreement. |
| Y7 | The answer relation | For a sign and a public valuation `ρ`: some answer of that sign and some admissible extension of `ρ` jointly satisfy the answer's bindings, aliases, choices, log, residual condition and result observations. One joint model per answer (D41). In this step an answer is abstract: a predicate on valuations, with its sign. |
| Y8 | Disjointness after projection | Derived, not assumed: if every positive answer establishes `G ρ` and every negative answer establishes `¬ G ρ`, for the **same** `G`, the two relations are disjoint at every `ρ`, even when their private extensions differ. Without soundness against a common invariant `G`, disjointness at every full valuation doesn't give it. |
| Y9 | Three binders | A private witness of the implementation is existential within one answer. A source existential needs negative evidence for every instance on its negative side. A local shared by two conjuncts stays in scope across both. Each gets a definition or a pinned example; none is conflated with another. |
| Y10 | Coverage | The specification of the evidence is given independently of the search. A specification defined as the successes of the search being certified makes coverage vacuous, and a theorem shows that. |
| Y11 | Not a failed search | A failed attempt to find one joint model doesn't implement strong negation. Nothing here derives negative evidence from absence. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| H1 | The laws of step NEG1 over a predicate; the public form as an instance; restriction | Required for NEG2.1 |
| H2 | `negComplete_and_iff`, `split_of_wem`, and the two directions of the reverse polarity, at an admissible valuation | Required for NEG2.2 |
| H3 | An instance where the split holds by weak excluded middle and no decision of either side is given | Required for NEG2.2 |
| H4 | The projection theorem (Y8) | Required for NEG2.4 |
| H5 | The hidden bit: disjoint at every full valuation, both relations true at the empty interface; and no invariant `G` exists for which both are sound | Required for NEG2.4, pinned |
| H6 | With `x` public in `x = 3`: the positive relation is `x = 3`, the negative `x ≠ 3`, disjoint, and together exhaustive for a decidable `x` | Required for NEG2.4 |
| H7 | The shared local (Y9): hidden across the conjunction, no valuation; hidden in each conjunct, one | Required for NEG2.5 |
| H8 | A source existential: negative evidence needs every instance; one refuted instance isn't negative evidence, with the example of `doc/NEGATION.md` | Required for NEG2.5 |
| H9 | Y10's vacuity | Required for NEG2.6 |
| H10 | Y2: an old answer relation, sound and covering for a rule set, stays sound after a sound rule is added and can stop covering; one example | Required for NEG2.6 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| C1 | Axioms of H1 to H10 | No classical axiom; pinned |
| C2 | An empty domain | Every law holds; the witness claim of Y3 is refused |
| C3 | A registry keyed by normalised program, as a definition in a test | Two claims with different sources collide; the keyed-by-source one keeps both |
| C4 | A search of both modules' statements for "fuel", "probe", "search" and "solver" | None |
| C5 | Step NEG1's pinned theorems | Unchanged in statement, or each change listed with H1 as its cause |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit unaffected.
- [ ] NEG2.1: H1, C2, C5. NEG2.2: H2, H3. NEG2.3 and NEG2.4: H4 to H6.
- [ ] NEG2.5: H7, H8. NEG2.6: H9, H10, C1, C3, C4.
- [ ] `doc/TRACE.md` gains section 92. `doc/reports/REPORT-NEG2.md` is added.

## Out of scope

- Residual structural disequality, repeated fields and late aliases. It is the next unit, on this step's answer relation.
- Complement generation; certified arithmetic complements; generated duals.
- Any change to the search. Concrete answers of the running search as instances of Y7 are reported on, not built.

## What to report back

In `doc/reports/REPORT-NEG2.md`: the status of each criterion and theorem; **design findings** against D43, `doc/NEGATION.md` and Y1–Y11, with evidence (this matters most). In particular: what the interface had to contain for `G` to be invariant; whether the answer relation fits the search's present candidates, and what a candidate lacks; whether Y8 has a converse; and what residual disequality will need from Y7. Don't edit `doc/DESIGN.md` or `doc/NEGATION.md`; propose changes in the report.
