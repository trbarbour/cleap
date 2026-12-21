# Task brief: step V20 (land V19; then one example from an accepted record to the invariant a refusal guards)

21 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-E12-G9-P18-A4-R4-M3-I6-V19.md` (section 2 and section 9, V19), and `doc/DESIGN.md` Q25

**Near the root:** `Cleap/Meta/PairTarget.lean` (124 modules downstream) and `Cleap/Meta/Regions.lean`. Part V20.0 is pull request 275 itself. The later parts are one pull request, opened after 275 has merged.

## Goal and scope

Pull request 275 (step V19) was held at `d53f2008` for three faults. Its thread has since pushed `c6f73b75` and `fbd03fe0`, which answer them and a fourth that Codex found. What is left for V19 is to confirm the repairs and land it. After that the validator's open question is no longer coverage: of 571 bodies 558 validate, and it still decides nothing, because no theorem says that its acceptance implies what the production refusal protects.

Parts, in stop order:

- **V20.0** Confirm the repairs on pull request 275 and land it, in comparison mode.
- **V20.1** The adequacy obligation for invocation facts.
- **V20.2** One list example, to a theorem.
- **V20.3** Instantiation indexed by the arrows that remain.
- **V20.4** The census, again.

You may edit `Cleap/Meta/PairTarget.lean`, `Cleap/Meta/Regions.lean`, `Cleap/Bridge/V18Lams.lean`, `Cleap/Bridge/V19Tests.lean`, new `Cleap/Bridge/V20*.lean`, and the J-series proof modules. `doc/TASK-P19.md` may add reasons in `PairTarget.lean`'s connection code; keep to the reader and validator.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

Read, not built (this environment can't build the audit's aggregate): the diff from `d53f2008` to `fbd03fe0`. `renumberLams` now applies one map to an occurrence's scope and to a value receiver's base, through choices (`renumberBase`). `readSpine` takes the head and the whole argument array, refuses a supply that `isSupplyArg` recognises and that isn't built from a scope's sites, and reads a function-typed argument as crossed. `readValue` resolves a bare local as it does an application. `#logic_summary` for `apply2` is emitted in `Cleap/Bridge/V18Lams.lean` and three of that module's pins changed. Codex's review of `fbd03fe0` was running when this was written.

Not answered by the diff: the review asked for a test in which **swapping** the two lambdas of a two-unit group fails; the fixtures `rnA` and `rnB` show the correct numbering validates. And the review separated a known violation (refuse) from an unsupported argument (no record); the repair refuses both.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| W1 | Before 275 lands | The coverage check examines every generated declaration of the tree (the count examined equals the count found, in the run's own output, never quoted in checked-in text). A mutant that swaps the two lambda references of `rnA`/`rnB` is refused. A mutant whose index is right and whose scope is wrong, and the reverse, are both refused. No exemption and no change to a pin outside `Cleap.Bridge.V18Lams` and the V19 modules. |
| W2 | `readSpine`'s two answers | A supply whose owner is established and isn't a legal site: refused, with the supply. An argument the reader can't classify: no record, with a typed reason. A test for each. Falling through to "ordinary argument" happens only for a term that contains no supply, decided by the same test the ordinary walk uses. |
| W3 | Mode | Comparison only, as V19. The production checks decide. The report's counts are a comparison's. |
| W4 | Adequacy | For the recursion and the matcher of V19's D1 and D2: every invocation the operational semantics makes is represented in the invocation relation, with its depth, site and supply. Stated against the generated equations, and proved before uniqueness is used. A deliberately empty relation is a test: uniqueness holds for it and adequacy fails. |
| W5 | The level of uniqueness | Per site, per call or per closure instance: the one the consumer of V20.2 needs, chosen there and said. |
| W6 | The matcher | Its alternatives are tied to the continuation the scrutinee selects. A fact about "some alternative" isn't used where "the selected one" is needed. |
| W7 | The example | One client that the production check refuses today for a list-borne supply (the report's J6 family), small. The theorem: if the validator accepts its records and the generated facts of W4 hold, then the support invariant that refusal G3 guards holds for it. With that theorem, and only for the exact class it covers, the comparison reports "refusal not needed"; production still refuses. |
| W8 | What stays unknown | An element selected from a list is an explicit unknown unless W7's client discharges a condition on every reachable element. No acceptance from "the list is non-empty". |
| W9 | Arrows | A record's instantiation is indexed by the arrows that remain after the supplies consumed so far. `apply2` and one three-arrow function, with partial application, return and re-application: composition is a theorem about records. Forwarding a parameter keeps its identity, its captured environment and its consumed prefix, and allocates no lambda. |
| W10 | Depth | `retCheck` returning for lack of depth is a separate outcome from "not a lambda", with a typed reason, and a test at the boundary depth. |
| W11 | Deferred | Proposal P3 of REPORT-V19 (the summary of a function value across modules). |

## Theorems

| # | Statement |
| --- | --- |
| H1 | Adequacy for D1's recursion: every invocation at depth `d` of the operational unfolding is in the relation, with its site and supply. |
| H2 | Adequacy for D2's matcher, tied to the selected continuation. |
| H3 | W7: validator acceptance and H1, H2 imply G3's support invariant for the example. |
| H4 | Composition of instantiation through partial application and return, for `apply2`. |

## Tests

| Id | Test |
| --- | --- |
| T1 | W1's three mutants. |
| T2 | W2: a closed supply (`[]`) to a chosen function: refused. An argument of a shape the reader doesn't know: no record, reason printed. |
| T3 | W4's empty relation. |
| T4 | W7's client through its public commands: production refuses; the comparison says the refusal isn't needed and cites H3. A mutant of the client that breaks the invariant: the validator rejects it. |
| T5 | W9: `apply2 f a b`, `(apply2 f a) b` through a `let`, and the three-arrow case; a mutant that reuses a consumed arrow. |
| T6 | W10 at the depth limit and one below. |
| T7 | V19's census repeated: validated, failed, missing, with each change explained. |

## Acceptance criteria

1. Pull request 275 merged with W1 shown in its report.
2. H3 proved with no hand-written fact about the example that a generator could have produced: each hypothesis is generated or is H1/H2.
3. Axioms: `propext`, `Quot.sound`; no `sorry`; `partial def` in metaprogram code only.

## Out of scope

Switching any production check to the validator. Polymorphic lists. Summaries of function values across modules. Mutual recursion beyond V19's.

## What to report back

`doc/reports/REPORT-V20.md`, and the entry `doc/trace/V20.md`: what H3 needed that the records didn't carry; the class the theorem covers, stated so that a later step can widen it; the census.
