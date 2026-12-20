# Task brief: step R1 (the milestone: one generated negative request, with an explanation that can be trusted)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-G3-NEG4-G4-V14-V15-P14-E8.md` (its judgement, "Three obligations before generating replies", and step 1 of its order), `doc/reports/REPORT-G4.md` (F3, F4), `doc/reports/REPORT-NEG4.md`, and `doc/DESIGN.md` D43, D41

## Goal and scope

Step G4 proved real negative results about the public pair `qa`, and built its request, its rule table and its three sample replies by hand. A proof that a reply would be valid, and a procedure that produces the reply from one run, are two accomplishments. This step is the second, for that one query.

Parts, in stop order:

- **R1.0** What is by hand today, listed, with the declarations that will go.
- **R1.1** Rules indexed by name.
- **R1.2** A declared rule table, and the specification derived from it.
- **R1.3** The reply computed from a request and one run's report.
- **R1.4** "No certificate found" against "no rule applies".
- **R1.5** The four faults.
- **R1.6** The client: a query, a declared table, the commands.

You may edit `Cleap/Bridge/NEG4Absence.lean`, `Cleap/Bridge/NegReply.lean`, `KicsLean/NegCertified.lean` (additions), `Cleap/Meta/NegClaim.lean`, G4's query module and new modules. `doc/TASK-A1.md` adds rules to the absence library in a new module; `doc/TASK-G5.md` and `doc/TASK-G6.md` edit the graph generators. Don't edit those.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

On Lean 4.25.0 at `7a7c743`:

- A checker with its two labels exchanged, `(absRule? ρ e).map swap`, satisfies the statement of `absRule?_sound` word for word (proved, no axioms). The theorem's conclusion `AbsRule ρ e` doesn't mention the name.
- `NegReply.unanswered (.cut ⟨.budget, 0, none⟩)` and the same with stage 41 have one type and one kind (`rfl`). Nothing ties the event to a round.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| P1 | Named rules | A relation indexed by the name: `AbsRuleN n ρ e`. The checker's theorem is `absRule? ρ e = some n → AbsRuleN n ρ e`. `AbsRule` is obtained by forgetting the index. A name is printed as certified only from a proof of the indexed relation. |
| P2 | Public rules | Where the list of rules that apply is part of a reply, each rule is invariant under agreement on the interface, one lemma per rule. Invariance of the disjunction alone isn't accepted. |
| P3 | The table | Declared by the user: a list of rule names from the library, per query (a command or an attribute; choose, record). The checker is the library's, restricted to the table. The specification's `negEv` is derived from the table; no hand `Spec` in the client. |
| P4 | Claims | `NegSound` and `NegCoversRules` are registered against the run the reply came from (NEG4's run identity). `RefComplete` is a property of the specification and is registered only where proved; for the open table it isn't. |
| P5 | The reporting function | `reply : Request → RunReport → NegReply …`, with a theorem relating the output to both arguments. `NegReply` keeps its three constructors. No reply is built by applying a constructor in a client. |
| P6 | A cut's origin | A reported cut event is an event of that run's report (a membership or equality, in the theorem of P5). With round-wide flags only, the reply says the round was cut; it makes no claim about a branch. |
| P7 | Two reasons | `Unanswered` separates *no certificate found* (the checker returned nothing) from *no rule applies* (a complete check of this table at this input, or a direct proof). The second needs a completeness theorem of the checker for the table; it is weaker than `RefComplete` and is named differently. |
| P8 | Preference | Where a certificate exists the reply is certified. A direct exclusion is returned only where it is proved independently and no rule applies, and is labelled as that. Cuts are reported beside any outcome, also beside a certified one. |
| P9 | Attainable | A certified reply carries a public-domain witness for its input (as `c6_request` does). A rule established at a valuation outside the public domain isn't offered as an answer. |
| P10 | Witnessed | An answer offered to a user is `Witnessed`; a valid residual with no witness is shown as "valid, unwitnessed". |
| P11 | Registration, rollback | Each new command is in the registration fixture and has an injected-failure test with a retry (step E8's wrapper). |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| A1 | P1's indexed soundness; `AbsRule` by forgetting | Required for R1.1 |
| A2 | P2, for the two present rules | Required for R1.1 |
| A3 | P5's theorem: a certified reply's rule holds at the request; an excluded reply's refutation is of the request's graph; an unanswered reply's reason is true of this run and this table | Required for R1.3 |
| A4 | P7: completeness of the checker for the two-rule table, and a statement that it doesn't give `RefComplete` (with `(2, 8)` at `(2, 7)` as the witness) | Required for R1.4 |
| A5 | For `qa` with the open table: generated `NegSound` and `NegCoversRules` of the reply's run | Required for R1.6 |

## Tests

| Id | Test |
| --- | --- |
| T1 | **A mislabelled rule.** The checker with labels exchanged: the logical conclusion is unchanged, A1 fails to type-check for it, and the command refuses with a message that names both labels. |
| T2 | **A foreign cut.** A cut event from a neighbouring round passed where this round's report is expected: refused by P6's theorem or by typing. And a successful answer with a cut elsewhere in the same round: the answer stands, the cut is reported beside it. |
| T3 | **An unattainable residual.** A rule that holds at a valuation with no public-domain witness: not offered (P9). |
| T4 | **A valid exclusion outside the table.** `(2, 8)` at `(2, 7)` under the open table: "no rule applies" (by A4), with the direct exclusion labelled as independent. Never "certified". |
| T5 | `(0, 7)`: certified, with its rule name from A1. |
| T6 | A sound partial checker that returns nothing on an input where a rule does apply (a fixture): the reply says "no certificate found", never "no rule applies". |
| T7 | G4's three hand replies are gone, or kept as references that the generated ones are compared with. |

## Acceptance criteria

1. The client module contains the query, the declared table and commands; no `Spec`, `RuleSet` or `NegReply` term written by hand.
2. Axioms: at most `propext`, `Quot.sound`; no classical axiom.
3. The report has a three-column table: generated, proved by hand, proposed.

## Out of scope

A negative search. Elimination of private variables. Rules beyond the two present ones (A1 of `doc/TASK-A1.md` adds them). The readable form of the graph.

## What to report back

`doc/reports/REPORT-R1.md`. Design findings matter most: whether the run report has what P6 needs or the round must keep more; whether the table is best declared per query or per type of query; what a user sees for each of the four faults, verbatim. `doc/TRACE.md` section 121 is reserved.
