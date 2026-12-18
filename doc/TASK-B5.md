# Task brief: step B5 (correctness when a view can return nothing; one assembled claim; the run theorem)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-B4-V4.md` (B4, items 1 to 5), `doc/reports/REPORT-B4.md` (F3, F4, F9, proposals 2 to 5), `doc/reports/REPORT-K4.md` (F6), `doc/reports/REPORT-V4.md` (P3), and `doc/DESIGN.md` D32, D41, L17, L19, L20, L22

## Goal and scope

Step B4 built three directions and a derived fourth, `Correct`. The phrase that matters in `SourceSound` and `Correct.spec` is "whenever the view returns a value". A branch can hold and have an instance while the view gives nothing, and `Certified` asks nothing of the view. So the combined theorem is correctness of the relation after the view.

Astra's countermodel: a reader that observes only 1, a supplied specification that observes only `(1, 0)`, a faulty target that returns 1 or 2, and a view that reads 1 as `(1, 0)` and 2 as nothing. The view's laws hold, the specification is inhabited and lossless, and the raw 2 is never examined.

## What was checked before this brief

On Lean 4.25.0 at `f5a2459`, in general form. For any program `P`, any predicate `p` on instances and any tuple `v0`:

```lean
def filt (p : β → Bool) (v0 : Val c) : Valuation → β → Option (Val c) :=
  fun _ b => if p b then some v0 else none

theorem filt_laws (S) (P : Program α) (p) (v0) (eSup : Tm [] c) (eRd : Tm [] a) (out)
    (h0 : Obs eSup v0) (hp : ∀ b, p b = true → out v0 = Faithful.enc b)
    (hpr : ∀ v, Obs eSup v → Obs eRd (out v)) :
    ViewLaws S P (filt p v0) eSup eRd out          -- no axioms
```

No premise mentions what `P` computes outside `p`. With goodness and typing, `ViewLaws.sourceSound` then gives `SourceSound S eSup (filt p v0) P` for every such program; and `Lossless` follows when `out v0` is the reader's only observation. So the laws, losslessness and supplied soundness together say nothing about an instance the view declines. The concrete instance on `oneTwo` wasn't run here (the test tree doesn't build in the drafting environment), and is B5.0.

Also read: the record decides correctness by comparing two claims' arguments by position when it is displayed (`sameSpec`, `Cleap/Meta/Capability.lean`), not by building a Lean term.

Parts, in stop order:

- **B5.0** Pin the countermodel on a query.
- **B5.1** Definedness, and the two transfers.
- **B5.2** Three facts of a supplied specification, recorded apart.
- **B5.3** One assembled claim.
- **B5.4** Lists: named, and conditional.
- **B5.5** The run theorem from `PathProgress`.
- **B5.6** The record's closer and counts.

Four tasks run beside this one: `doc/TASK-V5.md` (the generator; it builds `Correct` through B5.3 if that has landed), `doc/TASK-V6.md`, `doc/TASK-S7.md` (the branch search and store), `doc/TASK-P5.md`.

You may edit `Cleap/Bridge/Statement.lean`, `Cleap/Meta/Capability.lean`, `Cleap/Bridge/T6Run.lean` (the view's definedness), the claims tests, attribute lines of superseded hand registrations, and add modules and tests. Don't change the bodies of `Certified`, `Covered`, `CoversObs`, `SourceSound`, `Correct`, `ViewLaws`, `Lossless` or `PathProgress`; add beside them. For B5.5, state the new theorems in a new module on top of the present lemmas of `KicsLean/`, and don't edit the branch search, which S7 is changing.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Y1 | What `Correct` with a view claims | Correctness of the viewed relation. The record says "correct for this view" until Y3's two transfers are discharged, and "correct for the reader's relation" after. A partial view stays registrable: a user may filter results on purpose. |
| Y2 | Definedness | A view is defined on represented instances when, for every fuel and every coherent, well-typed valuation with a successful joint value, it returns something. Transported to candidates by soundness of the search. Immediate for the scalar view. For `t6View`, by decoding the typed number root. |
| Y3 | Two transfers, independent | Reader coverage from supplied coverage and `Lossless`: lift a reader observation, apply coverage, project each witness back under the same valuation, the stopping case included. Reader soundness from supplied soundness and definedness: obtain the view's result, apply soundness, then `project` and `projection`. A direct proof of reader soundness is also accepted. |
| Y4 | Three facts, each proved or unknown | **Specification:** inhabited (a constructive existential or a checked positive list), proved empty, or unknown. The empty case stays expressible, since a proof that a query has no solution is worth having. **Projection:** the converse, a strict loss (a reader observation with a proof that no supplied observation projects to it), or unknown. **Domain:** total on represented instances, partial with an example, or unknown. The absence of a converse proof is not a loss, and "restricting" is no longer a label. The record shows the output projection and the scope beside the claim. |
| Y5 | Provenance | Anchoring shows that the observed tuple is admissible. It doesn't show that a coordinate is the value of a particular binding, and the record doesn't say so. A claim of that kind needs a source environment interpreted independently; it is out of scope. |
| Y6 | Claim slots | A query may hold a reader claim and joint claims. Each is indexed by a named specification and view, checked against the actual context, program, instances and encoding; coverage also by schedule and scope. A second registration in an occupied slot is refused unless it says which it replaces. Two imported modules that fill one slot are diagnosed, at import or at the first command that reads the slot; say which. Until several slots exist, the single default slot follows the same rules. |
| Y7 | Assembly | One elaborator builds the application of a theorem that returns `Correct` from three checked proofs, and fails with the mismatch named. The record and a client command use that one result. The comparison at display goes. The axiom report of the composite covers all the evidence used, typing included when it is advertised. |
| Y8 | Lists | `e12` moves to `CoveredNamed`. `CoveredOn` stays registrable as a conditional capability, for a region where attainability is the question; it is shown as conditional and never counts as positive evidence or universal coverage. The empty list stays refused. |
| Y9 | The run theorem | Factor eventual fuel and node growth out of the solver clause, so that a path with an empty log needs the resource facts only. The finite derivation and its store are fixed before the threshold is chosen; say so in the statement, since a transformation that changed the store with the stage would not be covered. Generalise both uses of the reference run theorem (late rounds, and the stopping run), and keep a separate argument for early exhaustive stopping. Direct registration of coverage needs none of this. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| H1 | The countermodel on `oneTwo` with the stipulated reader `oneS`: view laws, `Lossless`, supplied `SourceSound` and supplied `Covered` hold for the filtering view, and reader `SourceSound` fails (T1 of step B4) | Required, pinned |
| H2 | Reader coverage from supplied coverage, the laws and `Lossless` | Required for B5.1 |
| H3 | Reader soundness from supplied soundness, the laws and definedness | Required for B5.1 |
| H4 | Definedness of the scalar view, and of `t6View`; its failure for H1's view, with 2 as the example | Required for B5.1 |
| H5 | `Correct` at the reader's term for `t6`, from its supplied claims through H2 and H3 | Required for B5.1 |
| H6 | A strict loss: for `zq` with `(zero, failed)`, the reader observation zero has no supplied observation that projects to it; and the specification is proved empty | Required for B5.2 |
| H7 | The run theorem from path progress, both uses, with the empty-log case from resource facts alone; the reference schedule as an instance; the two starved schedules as non-instances | Required for B5.5 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| O1 | The record of H1's query | "correct for this view"; domain: partial, with the example; no reader correctness |
| O2 | The record of `t6` after H5 | "correct for the reader's relation"; three facts shown |
| O3 | Assembly with a sound claim and a covered claim at different views; at different schedules; with named-only coverage | Each refused, naming the mismatch |
| O4 | Two modules that register one slot, imported in both orders | The same diagnostic in both orders |
| O5 | A registration over an occupied slot without naming what it replaces | Refused |
| O6 | A client command that returns the assembled proof term | Its type is `Correct …`, and the record's line comes from the same term |
| O7 | A coverage record at the default schedule, and at the control without a closer | Each names its closer |
| O8 | The four counts for `call5` and for `t6` | Generated, reusable, by hand for the query, registration by hand: shown apart |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] B5.0: H1, O1. B5.1: H2 to H5, O2. B5.2: H6. B5.3: O3 to O6.
- [ ] B5.4: `e12` migrated; a conditional list shown as conditional. B5.5: H7. B5.6: O7, O8.
- [ ] Every claim registered before this step keeps its status or gains a qualification; none is silently dropped or replaced.
- [ ] `doc/TRACE.md` gains section 69. `doc/reports/REPORT-B5.md` is added.

## Out of scope

- Provenance of a coordinate (Y5).
- Generated evidence for a supplied specification.
- An executable stopping rule from a threshold.
- A statement about rounds across a change of closer (D40).

## What to report back

In `doc/reports/REPORT-B5.md`: the status of each criterion and theorem; **design findings** against D32, D41 and Y1–Y9, with evidence (this matters most). In particular: whether definedness is better as a law of the view or as separate evidence; what a client loses when a view is partial on purpose; where a conflict of slots can be diagnosed in Lean's import model; what the run theorem's statement had to fix before the threshold; and whether `SchedProgress` still has a use. Don't edit `doc/DESIGN.md`; propose changes in the report.
