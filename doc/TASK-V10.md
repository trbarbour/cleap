# Task brief: step V10 (an allocating recursion: the lift's equation with its model, regions, reachable support)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-NEG1-B7-P8-P9-V8-S9-E4.md` (its section on V8), `doc/reports/REPORT-V8.md` (F5 to F9, P2 to P5), and `doc/DESIGN.md` D34, D38, L8, L15, L16, Q25

## Goal and scope

Step V8 paired one recursion whose step allocates a choice, by hand, in a restricted model: a lift over a supply written out as `recLS` (`Cleap/Bridge/AllocRec.lean`), a rule `CmpF.recNatS`, a read set indexed by fuel and supply, a typing context that types a whole region. It also found what stands between that and the emitter.

- That the generated lift **is** the model is by inspection (REPORT-V8 F5): the generated step draws its choice from site 1 of the supply and passes site 0 to the recursive call, and `recLS` copies that layout. No theorem says so.
- `Supp`'s choice case quantifies over every alternative index (`Cleap/Bridge/PairComplete.lean`: `∀ k, Supp R (alts k)`), unreachable ones included. So a finite read set exists only for a restricted class of scrutinees (REPORT-V8 F7).
- A context for an allocating recursion types a region by path suffix, and nothing checks that two regions don't claim one site.

This step proves the first, prepares the second beside the present predicate, and builds the third. The emitter keeps its refusal.

Parts, in stop order:

- **V10.1** The equation between the actual lift and the model.
- **V10.2** Regions by suffix: typing, overlap, delegation.
- **V10.3** Support over reachable alternatives, beside the present one.
- **V10.4** Read sets bounded by term, fuel and supply.
- **V10.5** The four tests kept apart.

Six tasks run beside or after this one: `doc/TASK-V9.md` adds a generator module of its own and doesn't edit `Cleap/Meta/PairTarget.lean`; this step may edit `PairTarget.lean` for the recogniser, and not the emitters of `PairGen.lean`. `doc/TASK-P10.md`, `doc/TASK-S10.md`, `doc/TASK-NEG2.md`, `doc/TASK-E5.md`, `doc/TASK-P11.md` don't touch these files.

You may add modules under `Cleap/Bridge/`, add a recogniser beside `IsRecL` in `Cleap/Bridge/PairRecRules.lean` and its generated proof in `Cleap/Meta/PairTarget.lean`, and add tests. Don't change the statements of `Supp`, `CmpF`, `Snd`, `CmpF.recNatS`, `CmpF.caseRecX` or `IsRecL`. Don't change how the lift allocates.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| H1 | The equation | `IsRecLS`, beside `IsRecL`: the generated lift of a recursion with a supply equals the model at the generated step, for every fuel, supply and argument. Proved by structural induction from the lift's own equations, as `IsRecG.of_eqs` does, by a generated proof. This turns "matches by inspection" into a theorem, and is the priority of the step. |
| H2 | Two obligations, apart | Across fuel: refinement, with a typing context fixed across fuels. Within a run: disjoint supply regions for independent invocations, and one identity for a shared call. A fixed context types a site when it is present; it proves neither that the site is allocated nor that it is fresh. No lemma of this step passes from one obligation to the other. |
| H3 | Regions | By path suffix, since paths are prepended. A region's typing entry covers every path with that suffix. |
| H4 | Overlap | Checked, nested suffixes included: a suffix of a suffix is inside the outer region. A subregion that an owner delegates to a callee is one thing; two independent owners that claim one site is a fault. The check tells them apart and names the site. |
| H5 | Vocabulary | `Fresh` for regions; `Supp` and `AgreeOn` for support on root assignments; the proved bridge (`agreeRoots_val`) to agreement of valuations where they are built from those assignments. No new name for a notion that has one. |
| H6 | Reachable support | A predicate beside `Supp`, whose choice case ranges over `k < ars.length` only. `Supp` stays, and implies it. Before any rule uses the new one, each consumer is shown to select an in-range alternative before the others are discarded: the selection under a valuation, the case rule, the recursion rule. A rule moves to the new predicate only with that proof. |
| H7 | What bounds a read set | The term, the fuel and the supply together. Removing unreachable indices isn't enough by itself: a successor costs no fuel, so one fuel still admits numerals of every depth. The read set is indexed by the scrutinee term as well. |
| H8 | Further extensions, named and refused | Private roots of a scrutinee; a base case that allocates. Each is stated as a limit of this step's rule, with the shape refused explicitly where a hand application would otherwise be attempted. |
| H9 | No cost claim | Nothing here bounds running time by fuel, and no statement says so. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| L1 | `IsRecLS` for the generated `addC` and for `stTwo`'s recursion: the lift equals `recLS` at the generated step, by a generated proof | Required for V10.1 |
| L2 | Step V8's pairing of `addC` restated at the **actual** lift, through L1, with no model in its statement | Required for V10.1 |
| L3 | A context that types regions by suffix; a site first exposed at a larger fuel was typed at every fuel | Required for V10.2 |
| L4 | The overlap check: sound for disjointness; a delegated subregion accepted; two owners of one site refused, the site named | Required for V10.2 |
| L5 | `Supp` implies reachable support; they agree on a term whose choices have no out-of-range alternative | Required for V10.3 |
| L6 | Each consumer of H6 selects in range: three lemmas | Required for V10.3 |
| L7 | A finite read set for a scrutinee outside step V8's class of holes over inherited roots: a choice with an unbounded tail of unreachable alternatives, bounded by term, fuel and supply | Required for V10.4 |
| L8 | The same scrutinee under `Supp`: no finite read set at one fuel | Required for V10.4, pinned |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| M1 | The swap of step V8 (`swap_case_not_cmpF`) | Still fails pairing; with the exchanged root private, pairs |
| M2 | Two independent calls of one allocating recursion | Disjoint regions; four histories |
| M3 | One shared call, read twice | One identity; the diagonal only |
| M4 | A choice with an unbounded unreachable tail | L7 and L8 |
| M5 | `#logic_pairing` on an allocating recursion | Still refused by name |
| M6 | A scrutinee with private roots; an allocating base case | Refused explicitly, each naming its limit |
| M7 | Axioms of L1 to L7 | No classical axiom; pinned |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned after merging `main`.
- [ ] V10.1: L1, L2. V10.2: L3, L4. V10.3: L5, L6.
- [ ] V10.4: L7, L8. V10.5: M1 to M7.
- [ ] No statement of an existing rule changed; the emitter still refuses.
- [ ] `doc/TRACE.md` gains section 94. `doc/reports/REPORT-V10.md` is added.

## Out of scope

- The emitter for an allocating recursion, and its dispatch to the indexed case rule (the step after, on L1 and L6).
- Mutual recursion; two or more fixed parameters.
- Pairs.

## What to report back

In `doc/reports/REPORT-V10.md`: the status of each criterion and theorem; **design findings** against D34, D38, Q25 and H1–H9, with evidence (this matters most). In particular: whether L1's proof is generic enough to be one lemma per recursion shape; what the overlap check needed to tell delegation from a clash; which consumers were hard to move to reachable support; what L7's read set looks like; and what the emitter now lacks. Don't edit `doc/DESIGN.md`; propose changes in the report.
