# Report: step B3 (certification and coverage as two registered statements)

18 December 2026 · brief: `doc/TASK-B3.md` · design: `doc/DESIGN.md` D32, D39, D41, L15, L20, L22 · review: `doc/REVIEW-V3-S4-P2.md` §§1, 3 · code: `Cleap/Bridge/Statement.lean` (the statements), `Cleap/Meta/Capability.lean` (registration, `#logic_record`, `#logic_claims`, `@[logic_schedule]`), `Cleap/Meta/Typing.lean` (`fixedTypedStmt`, `typingSource`) · tests: `Cleap/Bridge/T6Run.lean`, `Cleap/Bridge/ClaimsTests.lean`, `Cleap/Bridge/ClaimsTypingTests.lean` · trace: `doc/TRACE.md` §58

**Status: complete, B3.1 to B3.4.** Every check of `doc/CHECKS.md` passes on Lean 4.25.0 (strict build, audit, text checks and their self-test). The new theorems depend on at most `propext` and `Quot.sound`; their axioms are pinned. No audit pin moved. The registry keeps nine `source` results: the fixed statements of `source`, `sourceRaw` and `SourceLevelA`, and the messages that refuse them, are unchanged.

> **A run's two claims are now statements the record knows.**
>
> - **Certification** (`Certified S P`) is the conclusion of `searchIStages_cert`, for every schedule, list of indices, stopping mode and fee slice. Goodness and typing give it (`Certified.of_good_typed`); no solver law is needed.
> - **Coverage** (`Covered`, or `CoveredOn` for a named list) is per observation: one valuation, and from some index on every round of the stated schedule has a witnessed candidate whose branch holds under it and whose instance it reads as the observation; with stopping on, the stream has one or the run ended at an exhaustive snapshot that has one. The schedule is a parameter; a query states its own, the reference schedule by default.
> - Both register by hand or from generated evidence, under one audit. The record lists the evidence by hand and the generated evidence apart, says which kind of evidence it is, and for coverage shows the specification, the observations covered and the schedule. The combined claim is derived when both are registered.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| B3.1 the two statements | Done | `Certified`, `CandCovers`, `RoundsCover`, `StopCovers`, `CoversObs`, `Covered`, `CoveredOn`, `scalarView`, `defaultSchedule`, `SchedProgress` (`Cleap/Bridge/Statement.lean`) |
| B3.1 negative check W3 | Done. `t6_stages` (ten rounds evaluated) offered as coverage of `t6` is refused: the statement is universal over late stages | `ClaimsTests.lean`, W3 |
| B3.1 negative check W4 | Done. Certification offered for `hPairRes` (a pair-valued result, not typed) is refused with the typing source's reason, word for word as `#logic_typing` gives it | `ClaimsTypingTests.lean`, W4 |
| M1 | Done. `t6` certified, registered; evidence generated: `t6.good`, `t6.typed`; kind: an instance of the universal theorem `Certified.of_good_typed` | `t6_certified` (`T6Run.lean`) |
| M2 | Done. `t6` covered for every observation of the supplied `t6pS`, viewed by `t6View`, at the default schedule. S4's hand evidence is listed as hand evidence (`t6_derivation`, `t6_joint_paired`, `t6p_obs`, `t6_semA`, `t6_keysOK`, `t6_rootOK`, `instDemandBound`, …); generated: `t6.R`, `t6.good`, `t6.typed`, `t6.bbranching` and the lifted type's `LawfulBProbe` | `t6_covered`, `enc_ofVal`, `t6View` |
| M3 | Done. `e12` certified from generated evidence; its plain answer covered: the named list `[1]` of observations of `source% e12` with the registered encoding (a scalar query, so the reader's term) | `e12_cert`, `e12_plain_covered`, `e12_sem1` (`ClaimsTests.lean`) |
| M4 | Done, at every index of every schedule and every fee slice | `t6_not_covered_20` (`T6Run.lean`) |
| M5 | Done. The fixed statement and the program-based construction agree for a query of fuel alone (`e3`), a query of fuel and supply (`e1b`), and refuse together for a declaration with a parameter (`m5p`) | `ClaimsTypingTests.lean`, M5 |
| W1 | Done. `w1q` (an atom) with the unknown solver as its stated schedule's solver: certified (derived from `w1q.good`, `w1q.typed`); coverage unsupported, the message naming the missing `unknownSched.progress : SchedProgress unknownSched`. That evidence can't exist: `unknownSched_no_progress` | `ClaimsTests.lean` |
| W2 | Done. `w2q` (an atom on a constant, which the reader refuses): certified; coverage unsupported for want of a specification, with the reader's reason | `ClaimsTests.lean` |
| W5 | Done. `#logic_record t6` shows both claims, evidence by hand and generated apart, the kind, the specification with the reader's term beside it, and the combined claim derived | `T6Run.lean` |
| W6 | Done. `gq` (joint) registered as `source` (`SourceLevelA`) and as covered: both read joint, and the two statements name the same term (`isDefEq`, checked) | `gq_covered`, `ClaimsTests.lean` |
| W7 | Done. Generation off without a hand proof (`hOff`): `#logic_typing` says not typed, registration of certification refused with the same reason. With a hand proof (`hHand`): typed by hand, certification registered, the hand typing proof in its evidence | `ClaimsTypingTests.lean` |
| Nine `source` results | Kept | unchanged registrations; the existing record and refusal pins pass |
| TRACE §58, this report | Done | |

## 2. Design findings

**F1. Coverage is parameterised by schedule; a progress law is evidence about the schedule, not part of the statement (N2, D41).** I made the schedule a parameter of `Covered` and gave each query a stated schedule (`defaultSchedule`, or one declared with `@[logic_schedule q]`). Registration checks the theorem's schedule against the stated one.
- A statement over a progress law (any schedule whose solvers make progress) would be stronger than anything proved: the only run theorem is for the reference schedule (`run_witnessed_any`), and no solver is proved to satisfy `Progress` (D40). So the general route, `SchedProgress sch` with a run theorem for any indexed schedule, is open.
- `SchedProgress` is defined, and it is refutable where it should be: `unknownSched_no_progress`. In `#logic_claims` it is what a non-reference schedule lacks (W1).
- A proved coverage theorem at a stated schedule without progress evidence still registers (L22: a proof counts). An atom-free query can be covered under the unknown solver, since an empty log needs no solver (S4 T11).
- **Recommendation:** keep the schedule a parameter. Make the progress law the eligibility condition of a schedule for **derived** coverage, once the run theorem is generalised. Don't put it into the statement.

**F2. A supplied specification needs more than a label: it needs its view, and a projection law (N4).** For several values the observation is read off the valuation as well as off the instance (`t6View` reads `x` from `σ`). The view is where trust lives.
- A degenerate view weakens the claim silently. A view that ignores the instance makes any witnessed holding candidate cover every observation.
- The record now prints the supplied term and the view, with the reader's term beside it. Nothing ties them together: `t6pS_snd` is a theorem about the reader's term alone.
- **Proposal:** for a supplied specification of a pair, require a **projection law**: whenever `view σ b = some v`, the component the query returns is `Faithful.enc b`. For `t6View` it holds by definition. Register it with the claim, so that the reader's term and the supplied one are related by a checked statement and not only shown side by side.

**F3. The threshold depends on the observation (N2).** The statement is `∀ v, Obs e v → ∀ slice, ∃ σ J, …`. A uniform threshold over all observations is false for any specification with infinitely many observations whose fuel grows (the S5 target). The record says "observations: every observation of the specification" or "the named observations […]", and nothing about the threshold.
- **Proposal:** the record should say "threshold: per observation" for `Covered`. Where a theorem gives the threshold as a function of the observation, a later step can register that function and show it. I did not add one: no current proof exposes one, since `run_witnessed_any` gives `J` existentially.

**F4. The three kinds of evidence: computed, not declared (N7).** The record carries a `kind` per claim, computed from the proof term. A proof whose head is a library theorem applied to the query's evidence is "an instance of the universal theorem …" (`t6_certified`, `e12_cert`). Anything else is "a theorem about this query" (`t6_covered`). A finite table never reaches the record, since registration refuses it (W3). **Recommendation:** keep the field (`ClaimInfo.kind`) and keep it computed. A declared kind could claim more than the proof gives.

**F5. What the evidence walk lists (N5, D32).** The walk starts at the registered theorem and descends through the hand theorems of its own module and of the query's module. It stops at the library (`KicsLean`, `Cleap.Source`, `Cleap.Meta`, `Cleap.Std`, `Cleap.Prelude*`, the bridge's statements) and at generated declarations.
- It lists theorems and instances by hand, and generated theorems and the bundle `q.R`.
- It leaves out definitions, such as `t6pS` and `t6View`: they are part of the statement.
- For the reader's specification it adds the whole checked `Faithful` instance and the reader's instances, as `source` does, since the view may unfold to the encoding without naming them.
- Registration rebuilds the whole coverage statement with the query's own instances and compares it with the theorem's. Only the specification, its view and the list of observations are read off the theorem.
- The axiom profile covers the whole proof regardless.
- The cut at "own module" is a presentation choice. A hand theorem from another module (`t6_joint_paired`) is listed but not walked.
- **Open:** whether the record should list the full closure. For `t6` it would be several dozen bridge lemmas.

**F6. Certification requires typing evidence at registration, as `source` does (W4, D39).** The statement is in `q.ctx`. A theorem that proves `Certified q.ctx P` without typing is possible in principle. The brief's W4 asks for refusal with the typing source's reason, so registration needs `q.typed` (generated or by hand), through the same check as `source`. This is stricter than L22 alone would ask. I record it as a disagreement between L22 and W4, settled by the brief.

**F7. One statement, both modes of stopping (N2).** N2 says "or, with stopping". `CoversObs` is the conjunction of the rounds form (stopping off: every late round) and the stopping form, under one valuation. `coversObs_of_derivation` gives both from one derivation. The rounds form implies the stream form with stopping off (`searchIStages_of_round`). The stopping form needs goodness and typing at every fuel (REPORT-U1-run F4), which the route has anyway.

**F8. The combined claim is a conjunction, and its two valuations differ (N6, D41).** `certified_covered` is the conjunction, for one observation, of a covering valuation and certification of every displayed witness. For a named list (`CoveredOn`) it is `certified_coveredOn`, and the record says that it holds for the listed observations only (`e12`: `[1]`). Each displayed witness has its own certifying valuation, and for `t6` it differs from the covering one: the candidate's model is `[1, 0, 0]` while it covers `(2, 1)`. The record shows the combined claim as derived when both claims are registered, and `#logic_claims` derives it from the outcomes.

**F9. B3.4: there was a latent defect in the old constructor (N8).** `fixedTypedStmt` chose its arity by counting binders. For a declaration with parameters it built `q.L n` with arguments missing. Registration built its own statement from the program, which a parameterised declaration doesn't have. Now:
- `fixedTypedStmt` reads fuel and supply, or fuel alone, as `programOf` does, and refuses anything else.
- `typingSource` treats a `q.typed` of a parameterised declaration as another statement.
- Registration goes through `typingSource`, so the diagnostic and registration agree by construction (W7).
- It then checks independently, by `isDefEq`, that the statement is about the registered program (`typedStmtOfProgram`).

**F10. What S5 needs to register through these statements.** For each observation `v` of the specification (all of them, for `Covered`), S5 must supply:
- a joint derivation at some fuel under a valuation `σ`, whose value has an instance that the view reads as `v`;
- goodness and typing at every fuel;
- a branching bound common to the later terms.

`coversObs_of_derivation` then gives `CoversObs` at the reference schedule with any closer. For a recursive family the derivation is a function of the observation. The statement allows that, and the record would show the result as a theorem about one query. For a stated schedule other than the reference one, S5 also needs the run theorem generalised to `SchedProgress` (F1).

## 3. Proposals for `doc/DESIGN.md`

- **D41:** "Coverage is stated at the query's stated schedule (the reference schedule by default). A schedule's progress (`SchedProgress`) is the condition under which coverage may be *derived* there; a proved coverage theorem registers without it." (F1)
- **D41:** "A supplied specification of several values comes with its view and a projection law relating it to the reader's term." (F2)
- **D32:** "A claim's record lists its evidence by hand and generated apart, and the kind of evidence, computed from the proof; a finite table is refused at registration." (F4, F5)
- **D39:** "Certification, like `source`, needs the query's typing evidence at registration." (F6)
