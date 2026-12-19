# Task brief: step NEG3 (what a complement is: observations, declared evidence, three implications)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-S11-V12-G1-P12-E6.md` (its section on G1, item 4, and step 2 of its order), `doc/NEGATION.md` (unit NEG3), `doc/reports/REPORT-G1.md` (F5), and `doc/DESIGN.md` D43

## Goal and scope

**Start this step when step G2 has merged.**

Unit NEG3 of `doc/NEGATION.md` is "certify arithmetic complements". Before it can be built, the statement it is to meet must be fixed. In G1's code the negative evidence of a graph is the Lean refutation of the graph, and soundness and coverage don't read the sign. That is right for a logically complete complement and wrong for an open predicate, where a refutation may exist and no negative rule succeeds. This step fixes the interface on two examples at the two ends, and builds one small certified complement.

Parts, in stop order:

- **NEG3.1** The observation domain.
- **NEG3.2** One specification, two requests; declared negative evidence.
- **NEG3.3** The three implications, as three claims.
- **NEG3.4** The open predicate with no rules.
- **NEG3.5** A decidable arithmetic complement.
- **NEG3.6** One residual's validity against the family's coverage.

New modules, plus additions to `KicsLean/Graph.lean`. No statement of NEG1, NEG2, G1 or G2 changes. No other brief edits these.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

On Lean 4.25.0, no axioms:

- With `G`, `E⁻`, `R⁻` all `False`: `R⁻ → E⁻`, `E⁻ → ¬G` and `E⁻ → R⁻` hold, and `¬G → R⁻` doesn't.
- For `G x v := v = x + 1`: `¬ G 2 4`, `G 2 3`, and so not `¬ ∃ v, G 2 v`.
- `¬ Total v → ¬ srcGraph body p ρ v`: the source graph's negation holds at every partial observation.
- A family of results that are all gapped satisfies `ResultsSound`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| D1 | Observations | A specification carries an observation domain `O` (for number results: the total values). Soundness and coverage of either sign quantify over `O` only. A negative search is never asked to produce a partial value. |
| D2 | One specification | One structure holds the public interface, the graph `G`, `O`, and the declared negative evidence `E⁻ : Valuation → γ → Prop`, with `E⁻ → ¬G` on `O` as a field. A positive and a negative request are made from it; neither can be given another graph. The sign is a parameter of the request, and each claim below names the sign it is about. |
| D3 | Three claims | *Negative soundness*: `R⁻ → E⁻` (and so `¬G`). *Negative coverage of the rules*: `E⁻ → R⁻`. *Refutation completeness*: `¬G → E⁻` on `O`. Three definitions, three registrations. |
| D4 | The strong claim | `¬G → R⁻` is a theorem from D3's second and third, stated once. It is never the definition of coverage. |
| D5 | `graphEvidence` | Stays, as the evidence of a specification whose rules are complete. The general evidence takes `E⁻`. The first is an instance of the second. |
| D6 | Result against existence | A negative answer about `(ρ, v)` says nothing about `∃ v`. A request for "no result at `ρ`" is a different request with its own `E⁻`; it is stated, and not built. |
| D7 | Union | A complement of a specification whose positive side is a union of branches excludes every branch. A complement of one branch is not registered as a complement. |
| D8 | Merging | `ClosedUnderGlue` is a premise of each proof that merges, and of no interface. |
| D9 | A residual | *Valid*: a full result's `sat` implies its sign of the graph on `O`. *Family coverage*: D3. An answer shown as certified is a valid full result. A gapped result is shown as a diagnostic only; the unexplored remainder is a mark on the family (`Gap.incomplete` on the remainder, not on a certified alternative). |
| D10 | Cuts | Unresolved and cut are never negative evidence (G2's event). |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| E1 | D4 | Required for NEG3.3 |
| E2 | The open predicate: `G` and `E⁻` constantly false. The empty run is negatively sound and covers the rules; refutation completeness is false; the strong claim is false | Required for NEG3.4 |
| E3 | A complement for a linear atom over one public number root (`x ≤ c` against `x ≥ c + 1`): all three claims, with the negative answers from a search or a checked procedure | Required for NEG3.5 |
| E4 | For E3: an exact split (every `ρ` gets an answer of one sign) stated apart from a partial refutation procedure, with an example of each | Required for NEG3.5 |
| E5 | D9: validity of a result, and that validity of each shown answer plus a marked remainder gives no coverage claim | Required for NEG3.6 |

## Tests

| Id | Test |
| --- | --- |
| T1 | E2, with the strong claim's failure as a theorem. |
| T2 | An invalid observation with well-typed inputs: a partial value. No claim of either sign mentions it; a negative request doesn't return it. |
| T3 | The successor query at 2: `(2, 4)` gets a negative answer; hiding the output afterwards is refused (D6). |
| T4 | A two-branch positive specification and a complement of one branch: registration as a complement refused (D7). |
| T5 | A procedure that proves `x = 0` sufficient, leaves `x = 1` open, and proposes a bogus alternative: the first is returned as an answer, the second is marked unknown, the third fails validation. |
| T6 | A positive and a negative request from one specification; an attempt to check the negative run against another graph doesn't type-check (pin the error). |
| T7 | A cut beside a witnessed sibling in a negative request: no absence, the witness stands. |

## Acceptance criteria

1. No classical axiom in E1 to E5.
2. `doc/NEGATION.md` isn't edited; the report proposes its changes.
3. The audit covers what is generated.

## Out of scope

Duals of structural relations (NEG4), rules for open predicates beyond the empty case (NEG5), quantifiers and capsules (NEG6), disequality. Several public inputs.

## What to report back

`doc/reports/REPORT-NEG3.md`. Design findings matter most: whether `E⁻` is best a relation on valuations or on decoded public values; whether `O` belongs to the specification or to the result type; what "no result at `ρ`" needs; whether the exact split needed a schedule fact. `doc/TRACE.md` section 107 is reserved.
