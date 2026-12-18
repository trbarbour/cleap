# Task brief: step B6 (one interface for claims, stable under imports and later evidence)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-V5-V6-B5-P5-S7.md` (its first two sections, B5, and V5's P2 and P4), `doc/reports/REPORT-B5.md` (F3, F5 to F7, F9, proposals 2 to 6), `doc/reports/REPORT-V5.md` (F4 to F6, F8), and `doc/DESIGN.md` D32, D41, L19, L20, L22

## Goal and scope

Steps V5 and B5 ran in parallel and met in the middle. A fresh client now gets a theorem of reader correctness with no proof about its query, and a record assembles the same claim from registered evidence. The two halves don't yet make one interface. A user should be able to ask what is known without creating declarations, get a theorem of a type they name, and add evidence later without invalidating an earlier request.

## What was checked before this brief

On Lean 4.25.0 at `e3636c4`.

**Two commands, one spelling.** `Cleap/Meta/Capability.lean` declares the reporting command `#logic_claims q`, and `Cleap/Meta/PairGen.lean` declares a generating command with the same spelling (read). A scratch file with the same shape, an inspecting command declared first and a generating one with the same spelling declared later, shows what Lean does:

```lean
#twin foo    -- generate foo           (the inspecting command doesn't run)
#twin foo    -- error: generate: `foo` already exists     (no fallback to inspection)
```

So wherever the generator is imported, the reporting command is unreachable, and a second request is an error.

**The old schedule law isn't necessary.** For any schedule, let `wrapS sch` use the same stages and a solver that answers unknown on the empty store and is `sch`'s solver elsewhere. Then:

```lean
theorem path_wrap {sch} (h : PathProgress sch) : PathProgress (wrapS sch)      -- propext, Quot.sound
theorem not_sched_wrap (sch) : ¬ SchedProgress (wrapS sch)                      -- propext
```

The first holds because every recursive call of `solveW` is on a non-empty store. The second because `SchedProgress` quantifies over the empty store, which is satisfiable and never witnessed. With step B4's two starved schedules, the old law is neither sufficient nor necessary for derived coverage.

**Read, not run** (the generator's module doesn't build in the drafting environment): the name check at the head of the generating command refuses when `q.certified` or `q.sound` exists, so claims can't be added after a first request; a failed registration is detected by a change of a Boolean from no errors to some, which misses an error when an earlier unrelated one is already logged; `PairRoute.correct_of_claims` and `Correct.of_claims` are both `⟨hc, hs, hv⟩`; coverage in the generator names `defaultSchedule` literally.

Parts, in stop order:

- **B6.1** One theorem; two commands with two names.
- **B6.2** Claims that grow.
- **B6.3** A theorem of a named type, stable under imports.
- **B6.4** One account of origins.
- **B6.5** Coverage at a schedule, from that schedule's evidence.
- **B6.6** The relation proved, shown apart from the classification.

Five tasks run beside or after this one:

- `doc/TASK-V7.md` edits the emitters of `Cleap/Meta/PairGen.lean` (`emitCmpF`, `emitSnd` and what they call) and `PairTarget.lean`. **This step edits only the claims section of `PairGen.lean`** (from `claimNames` to the end of the generating command);
- `doc/TASK-P6.md` changes instance assumptions in the branch search and in the binder lists of `Cleap/Bridge/Statement.lean`. Don't change those binder lists here;
- `doc/TASK-P7.md` and `doc/TASK-S8.md` add modules;
- `doc/TASK-E3.md` starts when this step, V7 and P6 have merged.

You may edit `Cleap/Meta/Capability.lean`, the claims section of `Cleap/Meta/PairGen.lean`, `Cleap/Bridge/Statement.lean` (add statements; retire `SchedProgress` as a condition), `PairRoute.lean` (the duplicate only), `PathRun.lean`, the tests that pin records and claims, and add modules and tests.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Y1 | The assembling theorem | `Correct.of_claims`, beside the proposition. `PairRoute.correct_of_claims` goes; check for users first, and keep a forwarding theorem only if one needs it. The derivation lemmas of `PairRoute` stay. |
| Y2 | Two commands | `#logic_claims` inspects: it creates no declaration and changes no registration. Generation gets a spelling of its own (`#logic_derive_claims`, or another you record). |
| Y3 | Where the generator builds `q.correct` | It applies the constructor to the proofs it has just checked. It doesn't call the assembler there, since the premises aren't registered yet and the assembler would read the wrong environment. After registration, a test checks that the record's claim and the generated theorem have definitionally equal types, and audits the dependencies of each. Equality of proof terms isn't the test. |
| Y4 | Later evidence | A second request adds what is newly available. An existing declaration is reused only after its origin (generated by this command), its exact statement and its active registration are checked. A name held by anything else is a collision and is refused. A failed request rolls back its own additions and nothing else. |
| Y5 | Detecting a failed registration | By the messages the registration itself added, or by its result; not by a change of the log's error flag. |
| Y6 | A theorem of a named type | Two explicit requests: the reader's relation, and a named supplied specification and view. "Strongest available" stays, for interactive use, and says which it returned. A named theorem (`q.correct`) is about fixed arguments; a record describes the evidence selected now. Replacing a registration changes the second and not the first. |
| Y7 | Slots | Keyed by capability, specification and view, and for coverage also by schedule and scope, so that two legitimate schedules coexist. Certification is shared across views. Facts are resolved at use and attached where they belong: the domain to program and view, the converse to projection and source terms. The diamond tests of step B5 are kept through the change. |
| Y8 | Origins | Recorded when a declaration is created (generated by which command, or by hand) and when a registration is made (by a generator, or by an attribute written by hand), apart. The record shows two labelled measurements: direct premises of one bridge application, and transitive dependencies. "For the query" against "reusable" is shown as an estimate unless an attribute states it. One rule for both V5's test and the record; they read the surviving slot, as the assembler does. |
| Y9 | Coverage at a schedule | The eligibility of derived coverage is `ResourceProgress` and `LeafProgress` for that schedule, found as evidence registered with it. Both `coveredOutcome` and the generator take the schedule and its evidence; a better message alone would leave a custom schedule unusable. A query whose successful paths have empty logs needs `ResourceProgress` only. Direct registration of a coverage theorem needs neither. `SchedProgress` is retired as a condition, with the two theorems above pinned; keep it only if a weakened corollary for non-empty stores is wanted, and say so. |
| Y10 | What a record says was proved | The relation of the registered statement (joint, binding or raw), on its own line, apart from the reader's classification of the query. No line derives one from the other without a registered transfer. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| H1 | `path_wrap` and `not_sched_wrap`, with `wrapS` of the default schedule as the pinned instance | Required, pinned |
| H2 | For the four queries of step V5 and its client: the record's assembled claim and `q.correct` have definitionally equal types | Required for B6.1 |
| H3 | Coverage of `call5` at a second registered schedule (the reference schedule with every stage doubled will do), derived through the generator from that schedule's evidence, beside its coverage at the default | Required for B6.5 |
| H4 | A query whose every successful path has an empty log, covered at a schedule with `ResourceProgress` and no `LeafProgress` evidence | Required for B6.5 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| O1 | With both modules imported: inspect, inspect, generate, inspect, inspect | The environment and the active registrations are unchanged by each inspection; the two before agree, the two after agree |
| O2 | Soundness alone, derive claims, then completeness, derive again | The second request adds coverage and correctness; `q.sound` and `q.certified` are the same declarations as before |
| O3 | A hand theorem named `q.sound` before the first request | Refused as a collision, naming it; nothing added |
| O4 | A registration that fails, with an earlier unrelated error already logged | Detected; the request's additions rolled back; the earlier error still shown |
| O5 | A supplied view; then its converse and definedness imported | The explicit request for the viewed theorem returns the same type before and after. The request for the reader's theorem is refused before and succeeds after. "Strongest" says which it returned each time |
| O6 | A registration replaced after `q.correct` was generated | `q.correct` unchanged; the record names the new evidence |
| O7 | A hand proof registered by a generator; a generated proof registered by hand | Each shown with both origins |
| O8 | Coverage at a schedule with no evidence registered | Unsupported, naming the two facts wanted; not "no progress law" |
| O9 | The record of `call5`, and of the fresh client | Relation proved: joint. Classification: as the reader gives it. On two lines |
| O10 | The diamond tests of step B5, with schedule in the key | Unchanged |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] B6.1: H2, O1. B6.2: O2 to O4. B6.3: O5, O6.
- [ ] B6.4: O7, and V5's count test reading the same rule. B6.5: H1, H3, H4, O8, O10. B6.6: O9.
- [ ] No claim registered before this step is dropped or silently replaced.
- [ ] `doc/TRACE.md` gains section 74. `doc/reports/REPORT-B6.md` is added.

## Out of scope

- The emitters, and any widening of the fragment (`doc/TASK-V7.md`).
- Moving modules (`doc/TASK-E3.md`).
- A transfer between the joint and binding relations for a generated query.
- Reporting a suppressed entry of a stream for a view that isn't total.

## What to report back

In `doc/reports/REPORT-B6.md`: the status of each criterion and theorem; **design findings** against D32, D41, L19 and Y1–Y10, with evidence (this matters most). In particular: what Lean does with the two spellings in the real modules, and whether any test relied on it; what reuse of a declaration had to check; whether a named request ever changed type under import; what evidence a schedule should carry; and where the estimate of Y8 was wrong. Don't edit `doc/DESIGN.md`; propose changes in the report.
