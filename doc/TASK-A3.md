# Task brief: step A3 (one certificate language; what the linear checker can and can't find)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-M1-R2-A2-U2-G7-P16-V17-E10-I4a.md` (its section on A2, and R2 proposal 3), `doc/reports/REPORT-A2.md`, `doc/reports/REPORT-R2-NEG.md`, and `doc/DESIGN.md` D43

## Goal and scope

Two libraries of absence rules now stand side by side: the one step R2's search uses, and step A2's extension with the case split, projections, choice and the two-unknown refutation. The structural rules are in both. And the search for a linear refutation tries a small family of multipliers and reports nothing found in the words of an exact check.

Parts, in stop order:

- **A3.1** One extended library, one recursion.
- **A3.2** Embeddings from the old library.
- **A3.3** The linear checker's limits, stated and tested.
- **A3.4** Divisibility as a rule.
- **A3.5** The vector form for several private unknowns.

You may edit `Cleap/Bridge/AbsRules.lean`, `AbsCases.lean`, the library part of `AbsSearch.lean`, and A1's and A2's tests. `doc/TASK-R3.md` edits the request and checker interface in `NegTable.lean` and `AbsSearch.lean`; whichever is selected second for merging is refreshed then.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

On Lean 4.25.0 at `39ebc10`, with the atoms `1 ≤ y`, `1 ≤ z`, `y + z ≤ 1` written as `Σ + k ≤ 0`:

```lean
def cs : List (Atom [.nat, .nat]) :=
  [⟨.le, [(-1, .here)], 1⟩, ⟨.le, [(-1, .there .here)], 1⟩, ⟨.le, [(1, .here), (1, .there .here)], -1⟩]
#eval refutes (Γ := []) .nil cs [1, 1, 1]        -- true
#eval (findRefut (Γ := []) .nil cs).isSome        -- false
```

The checker accepts the multipliers; the candidate search (single atoms and pairs) doesn't find them. Also: no natural `y`, `z` have `2 * y = 2 * z + 1`; `(1, 1)` satisfies `1 ≤ y`, `1 ≤ z`, `y + z ≤ 2`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| K1 | One library | The extended `RuleLib` has one structural recursion over certificate trees. The transitional duplicate of the structural rules goes. |
| K2 | Compatibility | The R2 library stays as a compatibility test. Embeddings into the extended one preserve root, scope, admissibility where claimed, and the meaning of every old certificate. |
| K3 | Two kinds of change | A stronger checker (finds more of the same evidence) is told apart from a changed declaration of what counts as evidence (a new root, a wider `Adm`). The second is a change to tables and is listed in the report as such. |
| K4 | Signs | Multipliers on inequalities are non-negative; on equalities, of either sign. A zero multiplier omits the premise from the refutation. It doesn't make an operand of the source program optional: the demand and decoding conditions on every source operand stay where the rule's soundness needs them, and the conservative refusal of unhandled cancellation stays. |
| K5 | Admissibility | Defined by the checker (`refutes`), independent of which candidates a search tried. A certificate found by hand or by another procedure is as admissible as one found by `findRefut`. |
| K6 | Exactness | The search is exact only for a stated, decidable fragment (say: refutations supported on at most two atoms), with a proof; or it declines exactness. An empty result outside that fragment is "no certificate found". |
| K7 | Proposers | Any procedure may propose multipliers: a store closer, Fourier-Motzkin, a table. Only `refutes` is trusted. One better proposer is added if it is cheap; otherwise the three-atom case is accepted with a supplied certificate. |
| K8 | Parity | A separate rule with its own checked certificate: an equality whose coefficients on the unknowns have a common divisor that doesn't divide the constant. Linear combination isn't stretched to cover it. |
| K9 | Several unknowns | The vector equation for `freeN`: an explicit order of binders and of atoms, coefficients as a matrix row per atom, the check as one pass. Two unknowns is its instance. |
| K10 | The case split | The zero branch excludes bottom by monotonicity; the successor premise covers every tail, partial ones included. No theorem says that a body with a match has no uniform certificate: a contradictory outer guard can settle it. |
| K11 | Reads | A projection chain is read in the environment its bindings induce. An atom independent of the private roots is decided in the outer environment. A failed decode and a failed translation are two outcomes. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| B1 | K2's embeddings | Required for A3.2 |
| B2 | Soundness of the extended library over total observations, with invariance under public agreement, proved once | Required for A3.1 |
| B3 | K6: exactness for the stated fragment, or its absence stated | Required for A3.3 |
| B4 | K8's rule with its exclusion theorem | Required for A3.4 |
| B5 | K9, with A2's two-unknown rule derived | Required for A3.5 |

## Tests

| Id | Test |
| --- | --- |
| T1 | `1 ≤ y`, `1 ≤ z`, `y + z ≤ 1`: `[1, 1, 1]` checks; the pair search misses it; the reply says "no certificate found" without a supplied certificate and "certified" with one. |
| T2 | `2 * y = 2 * z + 1`: no linear certificate exists in the checked form (state why in the test's comment); K8's rule certifies absence. |
| T3 | `1 ≤ y`, `1 ≤ z`, `y + z ≤ 2`: not absent, result exhibited; no certificate checks. |
| T4 | A refutation with a zero multiplier on an atom whose operand doesn't decode: accepted as a refutation of the other atoms only if the rule's soundness doesn't need that operand; the test pins which. |
| T5 | A negative multiplier on an inequality: refused. On an equality: accepted. |
| T6 | A body with a match under a contradictory outer guard: a uniform certificate (K10). |
| T7 | Every certificate of R2's and A2's tests, through the embeddings, with unchanged printed explanations. |

## Acceptance criteria

1. One definition of each structural rule in the tree.
2. No classical axiom; axiom pins of A1, A2, R2 unchanged.
3. `doc/NEGATION.md` isn't edited; the report proposes its list of rules.

## Out of scope

A general linear solver. A third unknown beyond K9's statement and one test. Disequality.

## What to report back

`doc/reports/REPORT-A3.md`, and the entry `doc/trace/A3.md`: the fragment of K6; what K4's demand conditions are, rule by rule; what the first proposer beyond pairs would be.
