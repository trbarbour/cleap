# Report: step M1 (the milestone: one bounded private query, through the public commands)

20 December 2026 · brief: `doc/TASK-M1.md` (PR 233) · design: `doc/DESIGN.md` D41, D43, Q26 (not edited) · client: `Cleap/Bridge/M1Client.lean` (new, 77 lines) · tests: `Cleap/Bridge/M1Tests.lean` (new) · generators: `Cleap/Bridge/GraphGenPair.lean` (`RecordKind`, `numberRecord`), `Cleap/Bridge/NegTableGen.lean` (the number route) · trace: `doc/trace/M1.md` · Fable's ruling 1 (no escalation): `/mnt/project-files/m1/fable-ruling.md`.

**Status: M1.0 to M1.6 complete; F1 to F5 proved; T1 to T6 pass.** Axioms: `propext`, `Quot.sound` (pinned in `M1Tests`). The build (`--wfail`), the audit, inventory, coverage and the scripts pass.

The query: `bounded`: public `x : N`, `let y : N := free`, `atom!(x ≤ y) &> atom!(y ≤ 3) &> y`.

## 1. Design findings

**F1. The lines met in one place: the graph record.** The positive side (G5, U1, U2) needed nothing new: `#logic_graph bounded public x` already generated `bounded.graph_iff : x ≤ v ∧ v ≤ 3` and both read claims (U2's one-point rule). The negative side (R1, R2) refused, because R2's graph record was written only on the pair route. The record now has a kind (`pair` or `number`). On the number route, `#logic_graph` writes a record when there is exactly one public number and it is the first leading unknown. It emits no new declaration: the meaning fields name the route's existing `ctx`, `pub`, `body`, `opened`, `pubTyped`. `#logic_neg_table` derives the realisation (one `Real.free` at the root, read by `holeB N.L`, evidence by `decide` and `rfl`). This deviates from the wording of R2's B12 ("the consumer does not build the realisation"), not its purpose: a number has no joint readers to rebuild (Fable's ruling, Q1). Any other number shape gets no record and is refused by name.

**F2. Absence under a private binding was already in the library.** At 4 the library's exact table checker returns `letFree(guardJoint)`. Its root is the private binding's rule, and the joint contradiction of `4 ≤ y`, `y ≤ 3` sits under it (A1's admissible `letFree`, R2's `AdmA`). The proof enumerates nothing. The same certificate comes from a zero-budget run, because the negative side reads the source, not the run (F5).

**F3. No reply can say "not absent".** The absence request at 2 is answered `noRule` ("no rule of the table applies", with exact knowledge). That is the "refused" branch of N3, and it does not mean "not absent". The client exhibits the result 2 beside it through `coversAtRead`. A reply that itself says "not absent" with a witness would need a new reader or law (a status carrying a represented value from `coversAt`). Proposed, not built.

**F4. No rule excludes one value.** `libA`'s schemes all have scope "no result". So "4 is excluded at 2" (and "2 and 4 are excluded at 3") is the reply `excluded`: the user's refutation (`M1Client.not_result`, read off `bounded.graph_iff`, two lines), labelled "proved independently; … not a certified answer". The rule that would certify it is a guard atom on the result value, of scope `valueExcluded`: at `ρ`, the body `guard (atom) e` excludes `v` when the atom, read with `e := v`, fails. Proposed.

**F5. What a reader of the client cannot yet tell.** (a) That the reply at 2 for 4 is independent of the library: only its wording says so. (b) That the coverage claims assume the schedule's resource growth: that is in the command's message, not in the client. (c) Which of the two witnesses covers which answer at 2: `f2` proves only that they differ (by hand).

**F6. The next query that would cross a boundary this one doesn't.** A public number that is not the first leading unknown, or two public numbers (both refused by name today, F1), for example `let a := free; let x := free; atom!(a ≤ x) &> x` with `x` public. Or one value excluded by a rule (F4). Or two private unknowns, where A2's `CertX` would join as a `RuleLib` (REPORT-A2, proposal 6).

## 2. M1.0: what each command did on the query before this step (T1)

| Command | Before M1 | Now |
| --- | --- | --- |
| `#logic_graph bounded public x` | `graph_iff` generated (`x ≤ v ∧ v ≤ 3`, after U2) | the same, and a number record is written |
| `#logic_graph_sound`, `_covers` | `soundAt`, `soundAtRead`, `coversAt`, `coversAtRead` | unchanged |
| `#logic_neg_table bounded rules [guardAtom, letFree]` | refused: "has no public pair graph" | accepted: 9 declarations, claims `negSound`, `negCoversRules` |
| `#logic_neg_show` | n/a | the replies below |

## 3. Generated, by hand, proposed

| Part | Generated | By hand | Proposed |
| --- | --- | --- | --- |
| Positive (F1) | `graph_iff`, `soundAt`, `soundAtRead`, `coversAt`, `coversAtRead` | none | none |
| At 2 (F2) | coverage of 2 and 3 (`coversAtRead`); the reply `noRule` | `f2`'s "no one valuation represents both" (`rep_unique`, as G5's `t1_none`); the refutation of 4 (`not_result`) | a reply "not absent" with a witness (F3); a value-exclusion rule (F4) |
| At 4 (F3) | the reply `certified letFree(guardJoint)` and its tree | none | none |
| At 3 (F4) | `graph_iff`, `coversAtRead 3 3` | `v = 3` from `graph_iff` (one line); refutations of 2 and 4 | the value-exclusion rule (F4) |
| No budget (F5) | the reply, its cuts | `f5`, `zero_no_answers` are statements over the generated reply | none |
| Agreement (N8) | the number record | `t5` checks it by `rfl` | none |

## 4. Decisions, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| N1 | Done: the client imports two library modules, declares the query and table, and writes requests as values; `not_result` is a request's input | `M1Client.lean` |
| N2, F1 | Done | `M1Tests` F1 (`type_of%` pins) |
| N3, F2 | Done (F3 above for "no absence") | `f2`, `n3` |
| N4, F3 | Done | `f3` |
| N5, F4 | Done | `f4` |
| N6, F5 | Done: equal outcomes (`rfl`: the outcome does not depend on the report); the zero-budget cuts are `[budget cut at stage 0]`, the full run's round (stage 2) has none; the zero-budget run has no answers | `f5`, `zero_no_answers` |
| N7 | The second branch: `excluded`, labelled independent; the rule is named (F4) | `n3`, `f4` |
| N8, T5 | The negative query's body, interface and context are the graph's by `rfl`; the neighbour's body differs | `t5` |
| T1 | The record of M1.0 (§2); `second` and `twoPub` refused by name | `M1Tests` |
| T2 | The mutant returning `x`: its graph is the existential form (`∃ y, x ≤ y ∧ y ≤ 3 ∧ v = x`); 3 is in `bounded`'s graph at 2, not in the mutant's | `t2` |
| T3 | The mutant returning a fresh `z`: `graph_iff` not generated (two private unknowns), `soundAt` generated; 7 is in its graph at 2, so the public statement fails there | `t3` |
| T4 | The neighbour `y ≤ 4` at 4: `noRule`, and 4 covered | `t4` |
| T6 | The replies, verbatim (§5) | `M1Tests` T6 pins |
| Criterion 4 | Rollback of `#logic_graph` (the record included) and `#logic_neg_table` on the number route; registration of `#logic_neg_table`; the client view of `bounded` (29 lines, by name) | `M1Tests` |

## 5. The replies (T6), from `#logic_neg_show`

At 2, value 4 (with the user's refutation):

    excluded: a direct refutation of the graph, proved independently; no rule of the table applies, so it is not a certified answer
    cuts of the round, beside the outcome: none

At 2, the absence request (value 2):

    unanswered: no rule of the table applies (the checker is exact for the table at this input)
    cuts of the round, beside the outcome: none

At 4, the absence request:

    certified: no result at this input, by the rule letFree (tree letFree(guardJoint); witnessed at the canonical valuation of the input); uses library rules not enabled at the root: guardJoint (a table selects roots; subproofs come from the library)
    cuts of the round, beside the outcome: none

At 3, value 2 (with the user's refutation): as at 2 for 4.

At 4, from the zero-budget run: as at 4 above, with `cuts of the round, beside the outcome: budget cut at stage 0`.

## 6. Brief and design disagreements, and choices

- **B12's wording (R2).** The number record names no realisation; the negative table derives it (F1). Fable accepted it.
- **Choice: the generic refusal.** `#logic_neg_table` on a query with no graph now says "has no graph: run `#logic_graph q public …` first (… one public pair, … or one public number)"; the two pins in `R1Tests` and `R2Tests` were updated. A number graph without a record (another shape) has its own refusal.
- **Choice: the full run is round 2** of the default schedule, the first with no cut (rounds 0 and 1 have a budget cut).
- **Where the step stopped.** Nowhere in the brief's order. Not built, by the brief's rule: the "not absent" reply (F3) and the value-exclusion rule (F4).
