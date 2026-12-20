# Report: step R1 of the December 2026 design round (one generated negative request, with an explanation that can be trusted)

20 December 2026 · brief: `doc/TASK-R1.md` · design: `doc/DESIGN.md` D43, D41 · Fable's ruling 1 (no escalation) · code: `Cleap/Bridge/NEG4Absence.lean` (named rules), `Cleap/Bridge/NegReply.lean` (`RuleSet.invariant`, `Unanswered`), `KicsLean/NegCertified.lean` (`Run.ofNegEv`), `Cleap/Bridge/NegTable.lean` (new: the generic layer), `Cleap/Bridge/NegTableGen.lean` (new: `#logic_neg_table`, `#logic_neg_show`), `Cleap/Bridge/G4Query.lean` (hand replies removed) · client: `Cleap/Bridge/R1Client.lean` (new) · tests: `Cleap/Bridge/R1Tests.lean` (new) · trace: `doc/TRACE.md` §121

**Status: R1.0 to R1.6 done; A1 to A5 proved; T1 to T7 met; acceptance 1 to 3 met.**

**Disagreement with the brief, recorded.** The brief names this report `doc/reports/REPORT-R1.md`. That file is the report of the earlier step R1 (open answers, PR 43), so this report is `REPORT-R1-NEG.md`.

No claim statement changed. Nothing renamed (`absRule?_sound` keeps its statement, now proved by forgetting the index). `doc/DESIGN.md` not edited. `Unanswered.cut` is removed (Fable's ruling 1, item 3; F4).

## 0. R1.0: what was by hand, and what went

| Declaration (step G4) | Was | Now |
| --- | --- | --- |
| `M8Rule`, `rulesM8` (`G4Query`) | hand rule names and `RuleSet` | removed; `qa.negRules` generated from the declared table |
| `reply28`, `reply07`, `replyCut` (`G4Query`) | hand replies, built by constructors | removed; `qa.reply` computes each reply from a request and a run report |
| `wrongFirst_fails`, `t4` (`G4Query`) | hand facts about the hand replies | removed; T4 restated over the generated replies (`R1Client.t4`) |
| `specM8`, `runM8`, `c7` (`G4Query`) | hand open specification | kept, as G4's statement of C7 (Fable: may stay); not used by the replies |
| `cut_noNodes` (`G4Query`) | hand | kept; the client reads the same cut through `#logic_neg_show` |
| `at_`, `dom_at`, `pub_27`, `pub_07` (`G4Query`) | hand canonical valuations | kept for G4's tests; the replies use the generic `NegQuery.canon` |

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| R1.1, P1, A1 | Done. `AbsRuleN n ρ e`, one constructor per name with `AbsRule`'s premises; `AbsRuleN.forget`; `absRule?_soundN : absRule? ρ e = some n → AbsRuleN n ρ e`; `absRule?_sound` re-derived by forgetting. A `NamedChecker` carries the indexed soundness; a name is printed as certified only through `NegReply.certified`, which carries `AbsRuleN` for that name | `NEG4Absence.lean`, `NegTable.lean` |
| R1.1, P2, A2 | Done, one uniform lemma: `NegQuery.absRuleN_invariant n` (each named rule at the environment reads only the interface, from `EnvReads`). `RuleSet` gained the field `invariant : ∀ r v, S.iface.Invariant (holds r · v)`; the generated rules fill it with A2 | `NegTable.lean`, `NegReply.lean` |
| R1.2, P3 | Done. `#logic_neg_table q rules [guardAtom, guardProjAtom]`: a duplicate-free `Table`; the specification `q.negSpec` derived from it (negative evidence "some rule of the table holds at the input"); rule names `{n // n ∈ table}`; run `q.negRun = Run.ofNegEv q.negSpec`. Declared per query, by a command (F2) | `NegTableGen.lean`, `R1Client.lean` |
| R1.2, P4, A5 | Done. `q.negSound : NegSound q.negRun` and `q.negCoversRules : NegCoversRules q.negRun`, generated and registered against `q.negSpec` (`#logic_neg_claims` pins both rows naming `qa.negRun`). `RefComplete` is not registered; the strong claim is not offered (pinned) | `R1Client.lean` |
| R1.3, P5, A3 | Done. `reply c q tbl req rep : Answer c q tbl req β rep`. An answer's `cuts` equal `rep.cuts` by its type; its outcome is `at ρ hρ hin r hr` (ρ in the domain, `env 0 ρ` the request's input, `r : NegReply …`, `hr : Explains …`) or `unattainable`. A3: `certified_rel` (the run relates the observation to ρ, and a `Witness` exists), `excluded_noRule` (a refutation of the request's graph, and no declared rule holds), `noRule_true`, `noCertificate_true`, `reply_cuts`, `reply_outcome_round`, `reply_unattainable_iff` | `NegTable.lean` |
| R1.4, P7, A4 | Done. Completeness stated as exactness (Fable, item 4): `NamedChecker.exact` with `exact_spec`; `absRule?_exact`, `AbsRuleN.unique`; `onTable_noRule`. `R1Client.a4`: the library checker is exact and `¬ RefComplete qa.negSpec`, witness `(2, 8)` at `(2, 7)` | `NEG4Absence.lean`, `NegTable.lean`, `R1Client.lean` |
| R1.5, P6, P8, P9, P10 | Done; the four faults in §2 | `R1Tests.lean`, `R1Client.lean` |
| R1.6, T5 | `(0, 7)` at `(0, 7)`: certified by `guardProjAtom` (`t5`, `decide +kernel`; shown by `#logic_neg_show`) | `R1Client.lean` |
| T4 | `(2, 8)` at `(2, 7)`: "no rule applies" without a refutation (`t4_noRule`); with the user's direct refutation, `excluded`, labelled independent (`t4_excluded`); never certified (`t4`, last conjunct) | `R1Client.lean` |
| T7 | G4's three hand replies are gone (`#check Cleap.Bridge.G4Query.reply28` fails, pinned); `t4` restated over the generated replies | `R1Client.lean`, `R1Tests.lean` |
| P11 | `#registration_check` and `#e8_rollback` (injected failure, retry adds 9 declarations; also at the injection points `decl` and `bundle`) for `#logic_neg_table`; both for `#logic_neg_show` (adds nothing). After step E9 (PR 225) merged: `#logic_neg_table` is in `multiDeclarationGenerators` and `injectionPoints` (`E8Rollback.lean`), `NegTableGen` in `exampleGeneratorModules` (`Audit/Registration.lean`), and `E9Tests` imports `R1Tests` so the completeness checks see both commands (48 entry points, 17 generators, 7 injection points) | `R1Tests.lean`, `E9Tests.lean` |
| Acceptance 1 | The client has the table and commands, no `Spec`, `RuleSet` or `NegReply` term. The query `qa` is the tutorial's (`G4Tutorial`), imported, not restated (F6) | `R1Client.lean` |
| Acceptance 2 | Axioms at most `propext`, `Quot.sound` (`t4`, `a4`, `qa.negSound`, `qa.negCoversRules`, `swapped_not_indexed`, `t2_typing`, `t3`, `t6_direct` pinned) | pins |
| Acceptance 3 | The table below | §3 |

## 2. The four faults: what a user sees, verbatim

**T1, a mislabelled rule.** The checker `(absRule? ρ e).map swap`, offered with its unindexed soundness:

```
#logic_neg_table qt1 rules [guardAtom, guardProjAtom] checker (swapped) sound (fun h => swapped_unindexed h)
```
```
error: #logic_neg_table: the supplied checker's soundness does not elaborate against the indexed statement `check ρ e = some n → AbsRuleN n ρ e`: Type mismatch
  swapped_unindexed h
has type
  AbsRule ρ✝ e✝
but is expected to have type
  AbsRuleN n✝ ρ✝ e✝
the checker returns another rule's name on the library's sample of a rule: `guardProjAtom` on the sample of `guardAtom`, `guardAtom` on the sample of `guardProjAtom` (P1: a name is certified only from a proof of the rule of that name)
```

In the logic: `swapped_unindexed` (the unindexed conclusion holds) and `swapped_not_indexed` (the indexed statement fails, by `not_sound_of_sample` at the library's sample of `guardAtom`).

**T2, a foreign cut.** No answer about round 0 has a cut of round 1, however it is built: `Answer.cuts_stage` (the cuts are the report's by type, each at the report's stage), `t2_typing`, and `t2_foreign` for the generated answer. A certified answer keeps its round's cut beside it:

```
#logic_neg_show qa.reply req07 noNodes
```
```
certified: no result, by the rule guardProjAtom (witnessed at the canonical valuation of the input)
cuts of the round, beside the outcome: budget cut at stage 0
```

**T3, an unattainable residual.** At `(⊥, 7)` the rule `guardProjAtom` holds vacuously (`bot_rule`); the reply is not offered:

```
unattainable: the input is not total, so no observation of the public binder is it; nothing is offered
cuts of the round, beside the outcome: none
```

**T4, a valid exclusion outside the table.** Without and with the user's refutation:

```
unanswered: no rule of the table applies (the checker is exact for the table)
cuts of the round, beside the outcome: none
```
```
excluded: a direct refutation of the graph, proved independently; no rule of the table applies, so it is not a certified answer
cuts of the round, beside the outcome: none
```

**T6, a sound partial checker** (knows only `guardAtom`), at `(0, 7)` where `guardProjAtom` applies; also with a refutation supplied at `(2, 8)`:

```
unanswered: no certificate found (the checker returned nothing; it is not exact, so this says nothing about the rules)
cuts of the round, beside the outcome: none
```

The refusals of the command, pinned: an unknown rule ("unknown rule `wrongFirst`: the library's rules are [guardAtom, guardProjAtom]"), a rule twice, a second table ("`…qa.negChecker` already exists: one table per query …"), a query with no public pair graph.

## 3. Generated, proved by hand, proposed

| Generated (by `#logic_neg_table` from the declared table) | Proved by hand, once, in the library | Proposed |
| --- | --- | --- |
| `q.negChecker` (the library's, or a supplied one with its proofs) | `AbsRuleN`, `absRule?_soundN`, `absRule?_exact`, `AbsRuleN.unique`, `atomFalse_of` | a list-valued checker for overlapping rules (F5) |
| `q.negQuery` (the query's context, interface, environment, body, canonical realisation) | `NegQuery.spec`, `rules`, `run`, `absRuleN_invariant` (A2), `run_negSound`, `run_coversRules`, `canon`, `canon_dom`, `canon_env` | `#logic_graph` to emit `q.negQuery`'s data (F6) |
| `q.negTable`, `q.negSpec`, `q.negRules`, `q.negRun` | `Run.ofNegEv`, `negSound_ofNegEv`, `coversRules_ofNegEv` | the table per type of query (F2) |
| `q.negSound`, `q.negCoversRules`, registered | `reply`, `replyAt`, `Explains`, A3 lemmas, `Answer.cuts_stage`, `onTable_sound`, `onTable_noRule` | a refutation kept under an inexact checker as a separate, labelled outcome (F4) |
| `q.reply` | in the client: the user's direct refutation `not28` (a request's input); `a4` and `t4` (facts about the generated replies) | `Dom → Total` for a public pair, so `unattainable` states that no public valuation has the input (F3) |
| replies to requests, read by `decide +kernel` and `#logic_neg_show` | | the reply after a negative search: a cut as the reason, with its membership in the run's report (F1) |

## 4. Findings

**F1. The run report has what P6 needs, for R1.** A cut is reported as an event of the round named by the report (`RunReport.cuts := roundCuts j (roundI …)`), and the type of an answer fixes its cuts to the report's. The round keeps round-wide flags only, so a cut has no branch (`loc = none`) and the reply says only that the round was cut. In R1 the outcome comes from the checker at the input, never from the search, so no outcome depends on the round (`reply_outcome_round`, `rfl`). A negative search would need the round to keep the branch of each cut and the candidates it had, so that "unanswered because cut" could be stated as membership in that round; not needed here.

**F2. The table is declared per query.** A table is a property of a specification, and the specification here is the query's graph with declared evidence; a per-query command fits the one-query milestone and the "one table per query" refusal. A table per type of query (all queries on one pair route) would be a library default that a query could narrow; no test needs it.

**F3. `unattainable` is "the input is not total".** The certified outcome carries its witness (the canonical valuation, in the domain, whose input is the request's: P9). For `unattainable` the reply states that the input is not total; that no valuation of the domain has it needs `Dom → Total` of the public pair (Fable's risk 6), not proved: `pairAt σ p` is total when the runtime's semantics of the hole is a value, which `Dom` (coherent, well typed, canonical on the interface) should give, by a lemma on `WellTypedValuation` and the pair hole.

**F4. Two decisions recorded as Fable ruled.** `Unanswered.cut` is removed: a cut is beside an outcome, never its reason, in R1. Under an inexact checker a supplied refutation is not returned (the reply is "no certificate found"), because P8 returns a direct exclusion only where no rule applies, and an inexact checker can't say that; a separate outcome "excluded, rules unknown" would keep the refutation without claiming anything about the rules.

**F5. Exactness and overlap.** With the two present rules at most one applies (`AbsRuleN.unique`: their terms have different heads), so an exact checker returns one name. When A1 of `doc/TASK-A1.md` adds rules that can overlap, exactness as stated (the name returned is the name of every rule that applies) fails for any single-valued checker; a list-valued checker with "every rule that applies is listed" is the natural successor.

**F6. Where the query's data comes from.** `#logic_neg_table` rebuilds the canonical realisation from `#logic_pair_source`'s parts (`jointPartsOf`) and reads `q.env`, `q.envReads`, `q.body` from `#logic_graph`. The client imports the tutorial's `qa` rather than restating it, so the query is the one G4 proved facts about. The generated declarations are not compiled (`addDecl` only), so answers are read by the kernel (`decide +kernel`, also inside `#logic_neg_show`), not by `#eval`.

**F7. `wrongFirst` dropped.** G4's open specification had a second rule ("the first field is wrong") that is not a library rule; the table has the two library rules, so `(3, 7)` at `(2, 7)` is now "no rule applies", as `(2, 8)` is.

## 5. Proposals

1. **List-valued checker** for overlapping rules, with exactness as "lists every rule that applies" (F5); before A1's rules can overlap.
2. **`Dom → Total` for a public pair** (F3), so that `unattainable` carries "no public valuation has this input".
3. **An outcome for a refutation under an inexact checker** (F4), labelled "excluded; the rules were not decided".
4. **The round keeps each cut's branch and candidates** (F1) before a negative search reports "unanswered: cut".
5. **`#logic_graph` emits the negative query's data** (F6), so the table command reads one record.
