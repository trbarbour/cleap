# Task brief: step B4 (what the registered claims let a user infer: source soundness, view laws, named positives)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-B3-K3-P3-S5.md` (B3, and item 1 of its order), `doc/reports/REPORT-B3.md` (F1–F8), and `doc/DESIGN.md` D32, D39, D41, L15, L17, L20, L22

## Goal and scope

Step B3 registered certification and coverage at a stated schedule. Read on `main` at `0b0d0fe` (`Cleap/Bridge/Statement.lean`), four things about what they say:

1. **Neither bounds what the target adds.** `Certified` is about execution of the lifted program. `Covered` says every source observation is eventually represented. A target that faithfully runs a choice of 1 and 2 certifies both and covers a source that returns only 1. Both claims hold and 2 is spurious.
2. **`CoveredOn` promises nothing for an entry that isn't an observation.** Its body is `∀ v ∈ L, Obs e v → …`, so an impossible entry passes, and so does the empty list.
3. **The combined corollaries drop half of coverage.** `certified_covered` and `certified_coveredOn` take the pattern `⟨σ, h, _⟩` and return `RoundsCover` only; the stopping form is discarded.
4. **`SchedProgress` reads the stage's credit and solver and nothing else.** Set a schedule's node allowance to zero, or freeze its program fuel: the law is unchanged, and nothing is discovered.

A fifth, from Astra's review: `predQ_covered` is proved and its pinned record shows no covered row.

Parts, in stop order:

- **B4.1** Pin the negatives.
- **B4.2** Source soundness as a third statement.
- **B4.3** Named positives; the full conjunction.
- **B4.4** The two laws of a supplied view.
- **B4.5** The record: wording, scope from the checked type, the typed capability.
- **B4.6** The sufficient condition for derived coverage, stated; not yet a route.

Four tasks run beside this one: `doc/TASK-V4.md` (generator and `Cleap/Bridge/` pairings; it registers through these statements at its last part), `doc/TASK-K4.md` (solver and the default schedule), `doc/TASK-P4.md`, `doc/TASK-S6.md`.

You may edit `Cleap/Bridge/Statement.lean`, `Cleap/Meta/Capability.lean`, `Cleap/Bridge/T6Run.lean` (the view's laws), `S5Guard.lean` (registration of `predQ` only), the claims tests, and add tests. Don't change the bodies of `Certified`, `Covered`, `CoversObs` or `SchedProgress`; add beside them. `defaultSchedule` belongs to K4: don't change it here.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Z1 | Three directions | Certification, coverage and source soundness are independent, and reported apart. The combined badge stays the literal conjunction of the first two and says so. |
| Z2 | Source soundness | For a query, its specification and view: every candidate of every round of every schedule that holds under a coherent well-typed valuation with an instance the view reads as `v` has `Obs e v`. It quantifies over **every** holding valuation and instance a candidate represents, not over the returned model. Its evidence is the soundness direction of the source bridge (`Snd`, or `SourceLevelA`'s soundness half) with soundness of the search. |
| Z3 | Correctness | A fourth, derived claim when all three hold for one query and specification: what is shown is certified, what is represented is in the source relation, and every source observation is eventually represented. Named so that it can't be confused with the badge. |
| Z4 | Named positives | A second form beside `CoveredOn`: the list with a proof that each entry is an observation. The record says "the listed observations, each shown to be one" only for that form; for the bare form it says that an entry that isn't an observation is promised nothing. An empty list is refused at registration. |
| Z5 | The conjunction | The combined corollaries return `CoversObs` whole, rounds and stopping, under the one valuation. |
| Z6 | View: projection | Where the view returns a value, its output coordinate is the registered encoding of the actual instance. |
| Z7 | View: correspondence | Projecting the supplied specification's observations gives the reader's observations; the converse where the supplied one is a lossless enrichment. The other coordinate is tied to the declared source binding and its shared target root. A specification that restricts the query (a total pair beside a partial one) is registered as restricting, and owes no converse. The laws and their dependencies are evidence of the claim. |
| Z8 | Wording | "Threshold: per observation and fee slice." The short summary keeps the schedule, whether the specification is the reader's or supplied, and Z4's qualification. |
| Z9 | Scope from the type | What a claim covers is derived from the checked statement, not from the head of its proof. A recognised specialisation is identified by its theorem and arguments. An opaque wrapper gets the conservative reading. The evidence list stays short, with a full transitive view on demand; the audit covers the whole closure. |
| Z10 | The typed capability | The public capability is the conjunction of typing and `Certified`, with hand evidence accepted. A proof of bare `Certified` registers as evidence of that statement and is shown as not typed. |
| Z11 | Derived coverage | `PathProgress`: for a fixed finite path, depth, branching bound, fee slice and satisfiable non-empty leaf store, from some stage the fuel and nodes suffice and the solver finds a model at the allowance that reaches that leaf, each demand fixed before the stage. Defined, shown to hold for the reference schedule from `run_witnessed_any`'s ingredients, and shown to fail for the two starved schedules. Using it as the hypothesis of a general run theorem is a later step. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| T1 | A query `one ? two` with the supplied specification `one`: `Certified` and `Covered` hold, and source soundness fails, with 2 as the witness | Required, pinned |
| T2 | Source soundness for `t6` (from `t6_joint`) and for `e12` | Required for B4.2 |
| T3 | `SchedProgress` is preserved when the node allowance of every stage is set to zero; under that schedule no round has a candidate | Required, pinned |
| T4 | `SchedProgress` is preserved when program fuel is frozen at 0; under that schedule `call5`'s observation 4 is never covered | Required, pinned |
| T5 | The combined corollaries with `CoversObs` whole | Required for B4.3 |
| T6 | Projection and correspondence for `t6View` against `t6pS` and `source% t6`; `t6pS` is a lossless enrichment | Required for B4.4 |
| T7 | A degenerate view (constant) fails projection; a view that reads a spare root fails correspondence | Required for B4.4 |
| T8 | `PathProgress` for the reference schedule; its failure for T3's and T4's schedules | Required for B4.6 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| R1 | `CoveredOn` with an impossible entry; with the empty list | The first registers and the record carries Z4's qualification; the second is refused |
| R2 | The named-positives form with an entry that isn't an observation | Refused: the proof obligation can't be met |
| R3 | A wrapper theorem around `Certified.of_good_typed` | Same recorded scope as the direct proof |
| R4 | A proof of bare `Certified` with no typing | Registers as the bare statement; the typed capability is absent, with the typing source's reason |
| R5 | `#logic_record` for `t6`, `e12`, `call6`, `predQ` | Three directions shown apart; `predQ` has its covered row |
| R6 | `#logic_claims` short summary | Schedule, kind of specification, Z4's qualification, threshold wording |
| R7 | A joint specification of `(zero, failed)` beside its first projection | Registered as restricting; no converse asked |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] B4.1: T1, T3, T4, R1. B4.2: T2. B4.3: T5, R1, R2. B4.4: T6, T7, R7.
- [ ] B4.5: R3–R6. B4.6: T8.
- [ ] Every claim registered before this step keeps its status or gains a qualification; none is silently dropped.
- [ ] `doc/TRACE.md` gains section 63. `doc/reports/REPORT-B4.md` is added.

## Out of scope

- A general run theorem from `PathProgress`.
- Generated soundness evidence (`doc/TASK-V4.md`).
- An executable stopping rule from a threshold.
- Capsules and projection of private variables (D36).

## What to report back

In `doc/reports/REPORT-B4.md`: the status of each criterion and theorem; **design findings** against D41, D32 and Z1–Z11, with evidence (this matters most). In particular: whether source soundness should be stated for every schedule or for the stated one; what the correspondence law costs for a specification the reader can't produce; whether "restricting" needs more structure than a label; and what a client would need to turn the three claims into one sentence it can show a user. Don't edit `doc/DESIGN.md`; propose changes in the report.
