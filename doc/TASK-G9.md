# Task brief: step G9 (a dependent binding; a readable theorem for two witnesses)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-M2-R3-A3-U3-G8-P17-E11-I5-V18-CB2.md` (its section 3, on G8), `doc/reports/REPORT-G8.md`, and `doc/DESIGN.md` D34, D41, Q26

## Goal and scope

Step G8 generates graphs for two private binders that are allocated independently, and refuses a second binding that depends on the first. It emits the joint graph for two private binders with no arithmetic restatement.

Parts, in stop order:

- **G9.1** A readable theorem for two independent private witnesses.
- **G9.2** A deterministic dependent binding.
- **G9.3** A non-deterministic dependent binding: one identity for both reads.
- **G9.4** A typed list of independent bindings.
- **G9.5** The observation relation, stated.

You may edit `Cleap/Bridge/GraphPair.lean`, `GraphGenPair.lean`, `GraphRead.lean` (G9.1 only), `Binder.lean` and G8's modules. `doc/TASK-R4.md` and `doc/TASK-A4.md` edit the negative side.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| D1 | Two witnesses, readable | Nested existentials in binding order. A private variable is distinguished from the two components of one shared private pair: a pair contributes one binder with two numbers shared by all its projections. The existentials are eliminated only where step U3's laws apply; otherwise the nested form is the readable theorem. |
| D2 | Independence | Syntactic independence is a sufficient condition for the simultaneous route. A refusal, or a term the recogniser doesn't know, is no proof of dependence, and no message says so. |
| D3 | Deterministic dependence | For `let z := succ y` (and other deterministic, total-preserving bodies): a substitution lemma with a verified demand condition. The demand of `z` in the body becomes the demand of `y` it implies, and nothing stricter. |
| D4 | Non-deterministic dependence | The sequential rule: the binding's realiser preserves earlier observations, public agreement and typing, and gives every read of the bound variable one identity. No substitution into occurrences. |
| D5 | Laziness | A binding that is never read introduces no strictness, even when its right side fails. |
| D6 | Arity | A third independent binder goes through the list-based merge with a typed list of bindings and pairwise distinct footprints. Dependent bindings are an ordered telescope in which each entry refers only to earlier ones. No proof per arity. |
| D7 | The joint graph | The route that emits only the joint graph stays a capability of its own. |
| D8 | Observations | The graph claim is about total results. A statement in the owner's documentation and one theorem fix what is and isn't claimed for a partial one: the source can return a total result from a pair whose unused component is bottom; an undefined pair and a known pair of two undefined fields are **not** claimed interchangeable. No partial public observation is admitted here. |
| D9 | Still refused | A bare projection as a result; a projection as an operand of unification. By name. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| C1 | D1 for G8's two-binder query, with claims read through it | Required for G9.1 |
| C2 | D3, and generated claims for `let y := free; let z := succ y; atom!(x ≤ y) &> (y, z)`-shaped, `x` public | Required for G9.2 |
| C3 | D4, and generated claims for `let y := free; let z := (y ? succ y); (z, z)` | Required for G9.3 |
| C4 | D6: the simultaneous rule over a typed list, with two binders derived | Required for G9.4 |
| C5 | D8's theorem: a context that inspects the outer constructor distinguishes the two partial values | Required for G9.5 |

## Tests

| Id | Test |
| --- | --- |
| T1 | C3's query: no represented result is a mixed pair `(y, succ y)` or `(succ y, y)`. A scratch rule that substitutes `z` into both occurrences admits one. |
| T2 | `let z := failed; x` with `z` unused: has the result `x` (D5). |
| T3 | A private pair read as `p.1` twice and a private number: three existential numbers in D1's theorem, two of them shared by the pair. |
| T4 | Three independent private numbers against one public input. |
| T5 | A dependent binding the recogniser doesn't cover: refused with "not recognised", not "dependent". |
| T6 | G7's and G8's regressions, `t2_partial` included, unchanged. |

## Acceptance criteria

1. A minimal importing client requests each new shape through the public commands.
2. Axioms: at most `propext`, `Quot.sound`.
3. No statement of G7 or G8 is weakened.

## Out of scope

Negative requests on these shapes. Partial public observations. Nested pairs.

## What to report back

`doc/reports/REPORT-G9.md`, and the entry `doc/trace/G9.md`: what D4's "one identity" is in the proof; whether D3's class of bodies is a recogniser or a law; what a partial public observation would have to state.
