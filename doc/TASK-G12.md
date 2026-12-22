# Task brief: step G12 (a binding that always fails, and which query has which claims)

22 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-I10-V21-A6-G11-M5-P20-E14.md` (section 4, G11), and `doc/DESIGN.md` D34

**Near the root:** none expected. `Cleap/Bridge/GraphRead.lean`, `GraphGen.lean`, `GraphGenPair.lean`, `ChoicePick.lean`. `doc/TASK-M6.md` owns the value rules.

## Goal and scope

G11 refuses a readable graph when every alternative of a choice fails, since a quantifier over no numbers would deny results that don't read it. There is a rule without a quantifier.

Parts, in stop order:

- **G12.1** The undefined binding, read.
- **G12.2** A demand that depends on an earlier choice.
- **G12.3** A shared description of the bindings.
- **G12.4** The table of supported combinations.
- **G12.5** A deterministic binding between the unknowns and a choice.

You may edit the modules above, `GraphTele.lean`, and new `Cleap/Bridge/G12*.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Run in Lean 4.25.0 against `main` at `0ed84b2` (`propext` at most):

- `(∀ u, Derives ρ e u → u = ⊥) → (Derives ρ (let_ e t) v ↔ Derives (cons ⊥ ρ) t v)`: **a binding that derives only the undefined value is its body at the undefined value.**
- `choice failed failed` derives only the undefined value.

So no existential is needed and none may be written. The report's `failAll` (`(y, y)` beside a failing `_z`) keeps `(0, 0)` and `(1, 1)` by this rule.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Y1 | The rule | A binding recognised as always failing is substituted by the undefined value in the readable reading. A guard or a field that demands it is false or has no total result there; one that doesn't is unaffected. |
| Y2 | Recognition | Syntactic: `failed`, and a tree of choices all of whose alternatives are recognised. Anything else keeps the present refusal, with its reason. |
| Y3 | No dropping | The binding isn't removed as "unused": the case that decides is a body that reads it on one branch only. |
| Y4 | Refused is not empty | "No readable graph" and "no result" stay two replies. |
| Y5 | The description | One structure of recognised bindings, read before reduction: origin, class (free, deterministic, choice, undefined), the tree and its reserved roots. The number route and the joint route each prove that their reading realises it, and keep their own proofs. On programs both read, the two graphs, projected to one observation, are proved equal. |
| Y6 | The table | A command that lists, for each kind of query (closed or with public input; numbers or pairs; free, deterministic, choice; guard or none), which of pairing, readable graph, assembled claims and point decision is generated. It runs one representative of each kind. The checked-in copy is compared with it. |
| Y7 | `nestDet` | The reader of leading private binders passes a deterministic binding by its telescope entry. |

## Theorems

| # | Statement |
| --- | --- |
| H1 | Y1 for the readable reading, and generated for `failAll`. |
| H2 | Y5: equality of the two graphs on the common fragment. |

## Tests

| Id | Test |
| --- | --- |
| T1 | `failAll`; the same with the result reading `_z` (no result, stated as such). |
| T2 | `let c := 0 <|> 1; let z := failed; if c is 0 then 7 else z`: exactly 7. A mutant reader that drops `z`, and one that quantifies over its numbers, both caught. |
| T3 | An alternative that fails beside one that doesn't: unchanged from G11. |
| T4 | Y6's table against the statements of the reports (G11 section 7 C1 was overtaken by M5). |
| T5 | G10 and G11's statements and pins unchanged, except the refusals now served. |

## Acceptance criteria

1. Every refusal of the readable graph names one of a listed set of reasons.
2. Axioms: `propext`, `Quot.sound`. No `sorry`; `partial def` in metaprogram code only.

## Out of scope

Choices of functions. A binding that fails on some inputs only.

## What to report back

`doc/reports/REPORT-G12.md`, and the entry `doc/trace/G12.md`: which kinds in Y6 have a graph and no point decision, and why.
