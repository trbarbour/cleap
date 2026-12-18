# Task brief: step V4 (the correspondence generated: completeness and soundness of the pairing as a Lean derivation)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-B3-K3-P3-S5.md` (S5, and item 2 of its order), `doc/reports/REPORT-S5.md` (F5, F6, F8, F9), `doc/reports/REPORT-V3.md`, and `doc/DESIGN.md` D34, D38, D41, L15, L16, L22, Q26

## Goal and scope

Step S5 reduced coverage of a recursive query to one lemma, `covered_of_cmpF`: a proof of completeness of the pairing (`CmpF`) and five generated families give `Covered` for every observation. Goodness, typing, pathwise keys, legality and the branching bound are generated. `CmpF` is the one part still written by hand (`call5_cmpF`, `call6_cmpF`, `predQ_cmp`), by choosing rules and their arguments for each query.

This step generates it. The generator walks the term that `source%` read against the lifted term and emits a Lean derivation: completeness, which coverage needs, and soundness, which excluding an answer needs. A verified lifter is not the aim (D34). The aim is that a supported query gets both proofs with no rule chosen by hand, and an unsupported one is refused at the subterm that isn't supported.

`call5` is the measure. A result `4m` needs fuel above `m` (`call5_fuel_gt`), so no single fuel serves every observation; and moving the free choice inside the copies admits 2 (`call4M`'s shape). A test that asked only whether every multiple of four occurs would pass that mutant. So the soundness half is part of the milestone.

Parts, in stop order:

- **V4.0** Pin what is by hand today.
- **V4.1** Completeness generated, for choice, guard, variable, `let` over one target, and the recursive `let`.
- **V4.2** Soundness generated for the same forms.
- **V4.3** `call5`, `call6`, `call6U` and `predQ` with no hand pairing; the mutants refused.
- **V4.4** Registration through B3's statements.

Four tasks run beside this one:

- `doc/TASK-B4.md` edits `Cleap/Bridge/Statement.lean`, `Cleap/Meta/Capability.lean` and the claims tests;
- `doc/TASK-K4.md` edits `KicsLean/IntervalCloser.lean`, `RefSolver.lean` and the schedule default;
- `doc/TASK-P4.md` adds modules under `Cleap/Std/`;
- `doc/TASK-S6.md` adds modules under `KicsLean/` beside `Legal.lean` and `ExactStore.lean`.

You may add a generator module under `Cleap/Meta/` and tactic support beside `MonoTac.lean`, add modules under `Cleap/Bridge/`, edit `Cleap/Meta/Connect.lean` (emission hooks only) and add tests. Don't change the statements of `CmpF`, `Snd`, `paired_ofF`, `CmpF.letF`, `LetCmp`, `covered_of_cmpF` or any rule in `PairComplete*.lean`, `PairSound.lean`, `PairLetF.lean`, `S5Guard.lean`; add rules beside them where a form needs one. Registration statements belong to B4: use them as they stand on `main` when you reach V4.4, and merge B4 first if it has landed.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| H1 | What is walked | The source term is the reader's output for the declaration (`source%`), elaborated independently of the lifter. The target is the generated `q.L n s` through `toRef`. The generator proves a relation between the two; it doesn't construct either. |
| H2 | What is emitted | `q.cmpF : CmpF q.ctx [] .nil (source% q) fun n => (q.L n Supply.root).toRef` and `q.snd : ∀ n σ, Coherent σ → Snd σ .nil (source% q) (q.L n Supply.root).toRef`, for a query; the open forms with an environment for a declaration with parameters. |
| H3 | Obligations stay visible | Environment support, freshness of a root, disjointness of two choices and sharing are side goals of the rules. The walk discharges them by the means the other walks use (regions, site inequality by `rfl`, the context's entries) and reports the first it can't, with the subterm. It doesn't hide them in a bundled hypothesis. |
| H4 | The recursive `let` | Through `CmpF.letF` with `LetCmp.of_mono`. Monotonicity in the argument comes from the generated `f.L.mono`, as S5 found (REPORT-S5 F8); no hand lemma per recursion. |
| H5 | Failure | At the first unsupported subterm, with its source form and the rule that is missing. No partial proof is emitted, and no weaker statement is substituted. |
| H6 | Fragment | Number-valued, in a number-only context (`NatOnly`), with free variables, choice, linear atoms over variables, guards, `let`, calls read as `let`-chains, and `recNat` through generated recursion. Unification, checked conditionals, Boolean results and pairs are out; each is refused by name. |
| H7 | Soundness and exclusion | A value outside the source observations is excluded by `q.snd` and soundness of the search. The mutants are refused at generation or fail to typecheck against the original's source term; either way no `cmpF` or `snd` for the mutant against the original's specification exists. |
| H8 | Hand proofs | Stay as regressions. Each generated proof replaces a hand one in the route theorems, and a test states that the two prove the same statement. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| G1 | `call5.cmpF` and `call5.snd`, generated | Required for V4.3 |
| G2 | `call6.cmpF`, `call6.snd`, `call6U.cmpF`, `call6U.snd`, generated | Required for V4.3 |
| G3 | `predQ.cmpF`, `predQ.snd`, generated (a match on a free number with a field post below it) | Required for V4.3 |
| G4 | `call5_covered`, `call6_covered`, `call6U_covered` and `predQ_covered` re-proved from generated evidence only: one application of `covered_of_cmpF` with seven generated arguments | Required for V4.3 |
| G5 | Source soundness of the run for `call5`: every candidate of every round that holds under a coherent well-typed valuation with an instance `w` has `w` among the source observations (so `w = 4m`); from `call5.snd` and soundness of the search, with no table | Required for V4.3 |
| G6 | `call6U_only_zero` re-proved from `call6U.snd` | Required for V4.3 |
| G7 | For `call4M` (a fresh choice at each use): generation against `call5`'s source term fails, or the generated `snd` is for `call4M`'s own source term and that term observes 2; state which, as a theorem or a pinned refusal | Required for V4.3 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| C1 | The hand proofs' rule applications, counted before the step | Pinned; after V4.3 none is used by a route theorem |
| C2 | A query that unifies (`t6`) | Refused, naming unification |
| C3 | A query with a checked conditional; one with a Boolean result | Refused, each by name |
| C4 | Two choices allocated from one site by a hand-built term | The disjointness goal fails, and the message names the two choices |
| C5 | A call whose argument is used twice (`dbl`), and one whose argument is ignored and fails | Shared once; the ignored argument imposes no premise (`CmpF.letDrop` or `Demandless`) |
| C6 | `#logic_record call5` | Coverage with every dependency generated; the count of hand evidence is zero |
| C7 | Axioms of the generated proofs | No classical axiom; pinned |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned; new modules on the migration list.
- [ ] V4.0: C1. V4.1 and V4.2: the walks, with C2–C5.
- [ ] V4.3: G1–G7. V4.4: C6, C7, and `predQ`'s coverage registered (it is proved and unregistered today).
- [ ] No route theorem of this step names a pairing rule.
- [ ] `doc/TRACE.md` gains section 62. `doc/reports/REPORT-V4.md` is added.

## Out of scope

- Unification beside atoms in the generated correspondence; aliases (`doc/TASK-S6.md`).
- Mixed contexts: `covered_of_cmpF` stays over the lifted numbers.
- Steps that allocate, and mutual recursion (Q25).
- A verified lifter.

## What to report back

In `doc/reports/REPORT-V4.md`: the status of each criterion and theorem; **design findings** against D34, D41, Q26 and H1–H8, with evidence (this matters most). In particular: which side goals the walk couldn't discharge by the existing means; whether completeness and soundness share one walk or need two; what the first unsupported form costs to add; whether the generated correspondence makes `paired`, `source` and coverage one family of statements; and what a theorem for all first-order recursion over numbers would still need. Don't edit `doc/DESIGN.md`; propose changes in the report.
