# Task brief: step R2 (the negative request meets the certificate trees)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-R1-A1-G5-G6-V16-P15-E9-U1.md` (its section 1, R1 proposals 1 to 5 and A1 proposals 1 and 2, and step 2 of its order), `doc/reports/REPORT-R1-NEG.md`, `doc/reports/REPORT-A1.md`, and `doc/DESIGN.md` D43

## Goal and scope

Step R1 generates a negative request from a table of two named rules. Step A1 proves absence through certificate trees with ten root rules. R1 doesn't consume A1's trees. Joining them naively is wrong, and this step says how to join them.

Parts, in stop order:

- **R2.1** A checker that knows its table.
- **R2.2** Names as a list; one tree per name.
- **R2.3** Conclusion and knowledge as two fields; a proof's scope.
- **R2.4** The converse decoding law, and "unattainable".
- **R2.5** One graph record, read by the negative generator.
- **R2.6** A1's rules and bounds promoted to the reusable bridge; R1's client on them.

You may edit `Cleap/Bridge/NegTable.lean`, `NegTableGen.lean`, `AbsRules.lean`, `NEG4Absence.lean`, `Binder.lean` (additions), R1's and A1's client and test modules, and the graph generator where it writes the record (coordinate with `doc/TASK-E10.md`, which adds another record there: whichever merges second merges `main` first). `doc/TASK-A2.md` adds rules in a new module and builds on this step's checker interface; it may start before this merges, stating its rules against `AbsRuleA`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** Follow the integration rules of `doc/CHECKS.md` (20 December): `AuditAll` no longer pins totals, and a PR merges `main` only for a textual conflict or a need, not before review. Every command that emits a declaration has a registration test and an injected-failure test with a retry (step E9). Do not edit `doc/DESIGN.md`.

## What was checked before this brief

On Lean 4.25.0 at `6465d2f`:

```lean
example : absCert? (Γ := []) .nil (.pair (.failed : Tm [] .nat) (.failed : Tm [] .nat))
    = some (.pairFst .fail) := rfl
theorem right_valid : AbsRuleA (.pairSnd .fail) (Γ := []) .nil
    (.pair (.failed : Tm [] .nat) (.failed : Tm [] .nat)) := .pairSnd .fail   -- no axioms
```

The checker returns the left certificate; the right one is valid. `NamedChecker.onTable` checks globally and then filters by name, so with only the right-component rule enabled it would return nothing. Also by reading: `reply_outcome_round` holds by `rfl` (the outcome doesn't depend on the report); `Outcome.unattainable` takes `¬ Total req.input`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| B1 | Table-aware | The checker takes the table. It never computes one global answer and filters it. |
| B2 | Schemes and trees | The table is a finite list of rule schemes (root names). Proof trees are separate and may be many. |
| B3 | What a table restricts | Root explanations. Subproofs come from a fixed library, listed in the table's documentation and printed by the command. Disabling a rule doesn't forbid it inside another rule's subproof; the message says so. (If a recursive restriction is wanted later, it is a second kind of table.) |
| B4 | All names | On request, the reply lists the names of every enabled rule that applies, each with one checked tree of that root. Exactness for a name: it is listed iff some admissible certificate with that root exists. |
| B5 | One answer | The default. A table-aware search for one certificate, with a theorem that an empty result excludes every enabled root. |
| B6 | No products | Existence for a name isn't established by enumerating combinations of subproofs. The search for a root reuses one certificate per subterm. |
| B7 | Two fields | An outcome has a *conclusion* (what is proved about the request) and the checker's *knowledge* (exact for this table at this input, or not supplied). `exact = false` means "not supplied"; no message says the checker is incomplete on that ground. |
| B8 | Kept refutations | With knowledge not supplied and an independent refutation at hand: "output excluded, rule applicability unknown". With an exact check that finds no rule: the present "no rule applies", with the direct exclusion labelled independent. |
| B9 | Scope | Each rule scheme declares its scope: *no result at this input*, or *this value excluded*. `Status.render` words a certified reply from the scheme's scope. A fixture rule of the second scope must not print "no result". |
| B10 | Decoding, both ways | For the typed pair binder: every admissible valuation of the domain decodes to a total input (the converse of `dec_setAll`'s direction). Exposed as a capability of a binder that has it. With both: `Total u ↔ ∃ σ, Dom … σ ∧ dec σ = u`. |
| B11 | Wording | With the capability: "unattainable: no valuation of the domain has this input". Without it: "input is not total". Either is distinct from an attainable input whose graph is empty. |
| B12 | The record | The graph command writes one record: checked interface, environment, opening, domain, realisation evidence, as names of generated declarations. `#logic_neg_table` reads it and doesn't call `jointPartsOf` again. Proof dependencies are kept apart from the graph's meaning. One default table per query. |
| B13 | Cuts | Unchanged in this step: the outcome is independent of the round, and the report's cuts are shown beside it. The reply's doc comment says so, and says what a search-dependent answer will need (a stable branch reference; "this obligation remains open at this cut"). |
| B14 | Leaves | NEG4's two leaf rules are reused in the trees through explicit conversion lemmas, both directions where they hold. The explanation printed is a function of the checked certificate. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| C1 | B5: soundness of the table-aware search, and that an empty result excludes every enabled root | Required for R2.1 |
| C2 | B4: exactness per name | Required for R2.2 |
| C3 | B10 for the pair binder; the equivalence | Required for R2.4 |
| C4 | B14's conversions | Required for R2.6 |
| C5 | R1's generated claims for `qa`, on the new checker, with unchanged statements or the old ones derived | Required for R2.6 |

## Tests

| Id | Test |
| --- | --- |
| T1 | The pair of two failures with the table `[pairSnd]`, `[pairFst]`, both in each order: certified with the enabled root each time; with both, the list has both names. Run through the old filter in a scratch copy and record that `[pairSnd]` got nothing. |
| T2 | A term with many valid trees for one root (nested pairs of failures): the search returns one and does bounded work (count the checker's calls, pinned). |
| T3 | A rule disabled at the root and used inside an enabled rule's subproof: certified, and the message names the library use (B3). |
| T4 | A user checker with `exact` not supplied and an independent refutation: B8's first wording; never "no rule applies". |
| T5 | B9's fixture rule. |
| T6 | A non-total input: B11's two wordings, with and without the capability. An attainable input with an empty graph: neither. |
| T7 | `#logic_neg_table` after the graph record is rolled back by an injected failure: refused by name; retry. |
| T8 | R1's four faults, unchanged outcomes. |

## Acceptance criteria

1. `AbsRules` and the bounds modules are classified as library, not examples, in the module inventory.
2. No classical axiom; R1's and A1's axiom pins unchanged.
3. The report's table: generated, proved by hand, proposed.

## Out of scope

New rules (A2). A negative search. Search-dependent answers and branch references.

## What to report back

`doc/reports/REPORT-R2.md`. Design findings matter most: whether root selection is what a user expects of a table; what the search for one certificate costs on A1's largest test; which binders have B10's capability. The trace entry is `doc/trace/R2.md` (it replaces the reservation of TRACE section 131; `doc/CHECKS.md`, integration rules).
