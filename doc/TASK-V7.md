# Task brief: step V7 (the emitter for a recursive scrutinee; plain unary recursion)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-V5-V6-B5-P5-S7.md` (V6, and V5's P3), `doc/reports/REPORT-V6.md` (F2, F3, F6, P3), `doc/reports/REPORT-V5.md` (F2, F3, P3), and `doc/DESIGN.md` D34, D38, L15, L16, Q26

## Goal and scope

Two limits of the generated pairing are visible in the tree at `e3636c4`.

- **A recursive scrutinee is refused.** Step V6 proved the rule (`CmpF.caseRec`, `Cleap/Bridge/CaseRec.lean`), and the emitter still says "a case … whose scrutinee recurs" (`Cleap/Meta/PairGen.lean`). `caseHaz` is paired by hand only.
- **Plain unary recursion is refused.** The recursion table covers one recursion with one fixed parameter ("not a generated recursion with one fixed parameter", `Cleap/Meta/PairTarget.lean`). Step V5's fresh client had to define `sixPlus x y` and query `sixPlus x 0`.

This step lifts both. The first is a dispatch with premises, and a dispatch alone can't promise uniform support for a recursion that allocates; so the boundary is stated and tested.

Parts, in stop order:

- **V7.1** The emitter for `CmpF.caseRec`.
- **V7.2** `caseHaz` and three more shapes as generated clients.
- **V7.3** Plain unary recursion.
- **V7.4** A second fresh client.

Five tasks run beside or after this one: `doc/TASK-B6.md` edits the claims section of `Cleap/Meta/PairGen.lean` (from `claimNames` on). **This step edits the emitters and `PairTarget.lean`, and not that section.** `doc/TASK-P6.md`, `doc/TASK-P7.md` and `doc/TASK-S8.md` don't touch the generator. `doc/TASK-E3.md` starts when this step, B6 and P6 have merged.

You may edit `Cleap/Meta/PairGen.lean` (emitters), `PairTarget.lean`, `MonoTac.lean`, add rules beside those of `Cleap/Bridge/CaseRec.lean` and `PairRec*.lean`, and add tests. Don't change the statements of `CmpF`, `Snd`, `CmpF.caseF`, `CmpF.caseRec`, `Snd.recNat` or `CmpF.recNat`. The reader keeps a source case as a case: no `let` is introduced for a scrutinee.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| W1 | Dispatch | On whether the translated family of the scrutinee depends on fuel: `CmpF.caseF` where it doesn't, since it asks less of the successor branch; `CmpF.caseRec` where it does. |
| W2 | Premises of the second rule, each generated | Completeness of the scrutinee's family; its refinement; its uniform support; completeness and refinement of the zero branch; completeness of the successor branch at each predecessor; its monotonicity in fuel and predecessor together. |
| W3 | A missing premise | The first that can't be discharged is reported, with the subterm and the premise's name. Nothing partial is emitted. |
| W4 | The boundary | Uniform support is discharged for the recursions the table reads today. A recursion whose step allocates is refused at that premise, by name (Q25). |
| W5 | Soundness | Unchanged: `Snd.case` at each fuel. A query whose completeness is refused keeps soundness alone (step V5). |
| W6 | A regression that stays | One example whose completeness premise is unsupported for a reason this step doesn't remove, kept with soundness alone, so that the independence of the halves stays tested when `caseHaz` becomes accepted. Say which reason. |
| W7 | Unary recursion | Zero and one fixed parameters are cases of one fixed environment in the table and in the rules. No dummy argument is manufactured in the source term the reader shows. The existing one-parameter route is unchanged. |
| W8 | What stays out | Two or more fixed parameters, a parameter that changes in the recursive call, and allocation in a step. Each refused by name. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| L1 | `caseHaz.cmpF` and `caseHaz.snd`, generated; its claims and `caseHaz.correct` through the claims generator | Required for V7.2 |
| L2 | A free variable shared by the scrutinee and the selected branch: generated, with every observation on the diagonal of the sharing | Required for V7.2 |
| L3 | A zero branch that fails, under a recursive scrutinee: generated; every observation comes from the successor branch | Required for V7.2 |
| L4 | A case nested in a recursive argument: generated | Required for V7.2 |
| L5 | A unary recursion `six : N → N` and the query `six free`: both halves and `q.correct`, generated | Required for V7.3 |
| L6 | The source observations of L5's query are the multiples of six, stated against `source%` and proved; and the same set for step V5's `sixFree` | Required for V7.4 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| M1 | The hazard theorem of step V6 (`caseHaz_hazard`) | Still proved; the generated proof doesn't keep the first predecessor |
| M2 | W6's example | Soundness registered; coverage absent, with the reason named |
| M3 | A recursive scrutinee whose step allocates a choice | Refused at uniform support, naming it |
| M4 | A recursion with two fixed parameters; one whose parameter changes | Refused, each by name |
| M5 | The second client module: imports what step V5's client imports, defines `six`, asks for the claims | `q.correct` with no hand lemma; both clients kept as controls |
| M6 | The types of L5's generated theorems | No extra argument in the source term or the target |
| M7 | Axioms of L1 to L5 | No classical axiom; pinned |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] V7.1: W1 to W3 in the emitter, M3. V7.2: L1 to L4, M1, M2.
- [ ] V7.3: L5, M4, M6. V7.4: L6, M5, M7.
- [ ] No pin of an earlier step changes except those that named the refusal now lifted; each is listed.
- [ ] `doc/TRACE.md` gains section 75. `doc/reports/REPORT-V7.md` is added.

## Out of scope

- Allocation in recursive steps and mutual recursion (Q25).
- Unification, Boolean results and pairs in the pairing.
- The claims commands (`doc/TASK-B6.md`), and moving modules (`doc/TASK-E3.md`).
- A theorem about a fragment (Q26).

## What to report back

In `doc/reports/REPORT-V7.md`: the status of each criterion and theorem; **design findings** against D34, D38, Q26 and W1–W8, with evidence (this matters most). In particular: which premise of W2 was hardest to generate and why; what uniform support would need for an allocating step; whether one rule could serve both dispatch cases without asking more by hand; what the fixed environment looks like for two parameters; and what the two clients still had to import. Don't edit `doc/DESIGN.md`; propose changes in the report.
