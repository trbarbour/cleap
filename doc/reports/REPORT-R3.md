# Report: step R3 (a request says which question it asks)

20 December 2026 · brief: `doc/TASK-R3.md` (PR 248) · design: `doc/DESIGN.md` D41, D43 (not edited) · library: `Cleap/Bridge/NegTable.lean`, `Cleap/Bridge/ValRule.lean` (new), `Cleap/Bridge/AbsSearch.lean` (A6), `Cleap/Bridge/Binder.lean` (A5) · generator: `Cleap/Bridge/NegTableGen.lean` · client: `Cleap/Bridge/M1Client.lean` (79 lines) · tests: `Cleap/Bridge/R3Tests.lean` (new), R1's, R2's and M1's tests · trace: `doc/trace/R3.md` · Fable's ruling 1 (no escalation): `/mnt/project-files/r3/fable-ruling.md`.

**Status: R3.1 to R3.6 complete; A1 to A6 proved; T1 to T7 pass.** Axioms: `propext`, `Quot.sound` (R1's, R2's and M1's pins unchanged; R3's pinned in `R3Tests`). M1's client has no dummy output value and no hand refutation, and builds alone in 79 lines.

## 1. Design findings

**F1. Two types read better in a client than an indexed family, with one shell.** Following Fable's ruling (P1), the requests are two types, not the brief's literal forms: `Request` (with `Request.value x v`) and `AnyRequest` (with `Request.any x w?`, no output field). The answer is one shell, generic in the payload at a valuation: `OutcomeG q input E` (the payload at the canonical valuation, or `unattainable` with B11's proof) and `AnswerG` (the round's cuts beside it). `Outcome`/`Answer` and `AnyOutcome`/`AnyAnswer` are its two instances, with payloads `Explained` and `AnyExplained`. Domain failure, the payload and the cuts are stated once (`replyG`, `replyG_cuts`, `replyG_outcome_round`, `replyG_unattainable_iff`, `replyG_noVal`). A status is a function of the payload by a class (`HasStatus`), so `ans.outcome.status` reads the same for both. In the client the request's type says the question, and a reply function per question (`q.reply`, `q.replyAny`) keeps the two apart at the call site; an indexed family would put the kind in an argument the client must also write. The cost: `#logic_neg_show` reads two status types.

**F2. Q7's inverse relation, for a result that is not a variable, is open.** The value guard (`ValRule.valGuard`) needs the result to **be** the private variable: `resVar?` reads it through the guard chain and `le_of_resVar` proves that every derived value is below the variable's; at a total output they are equal (`Total.le_eq`). For `return 1` (T3) there is no such lemma, and the scratch rule that substitutes anyway is refuted (`R3Tests.t3`). For a result `f y` with `f` injective on totals, the relation would be `f⁻¹`, with a proof that every derivation of `v` binds `y` to `f⁻¹ v`; for `y + 1` that is `pred`. For a non-injective result (`min y 3`) the inverse is a set, and the rule must show every element of the preimage violates a guard: that is the readable equivalence (`graph_iff`) route, which the brief allows as the alternative premise. Restricted now to one private binder at the top whose result is `.var .here`; nested binders and other results are proposed (§5).

**F3. Atom inspections grow with the square of a guard chain** (measured on the live search, not optimised; Q12). A chain of `n` guards whose atoms all hold, at a total input: visits `n + 1` (A6 bounds them by `tmSize`, `2n + 1`), atom inspections 2, 5, 9, 14, 20, 27, 35, 44 for `n` = 1 to 8, that is `n(n+3)/2`: at each node `guardHead?` inspects the head atom and `jointFalse` rescans every remaining leading atom. For `bounded` the search makes one visit (the private binding) and inspects its two leading atoms once (the bounds check). A6's doc comment says that it bounds visits only.

**F4. A supplied checker keeps its statement over step A1's library.** The command's library is now the sum `libAV = libA.sum libVal`, so a supplied checker would have to speak of sum certificates. It is lifted instead (`TableChecker.liftInl`): it reads the table's roots from step A1's library, and it is exact only where the table enables no value rule. Its message says so.

**F5. The number route keeps the hole binder; A5 is proved for `numB` beside it.** Q10 asks that M1's first-leading-number record use the converse decoding law of `numB`. Switching the record's binder to `numB` would need `env_real` at every valuation, and the realisation (a free number read by its hole, `holeB N.L`) decodes differently from `numB` off the domain (a non-numeral root: `valOf` gives `⊥`, `gval` a partial number). So the record keeps `holeB N.L` with `holeB_exhaustive`, and A5 is proved for `numB` (`numB_exhaustive`) and lifted to a number selection (`NumSel.decode_total`), beside the realisation direction (`NumSel.total_vals`). A decision where the brief and the code disagree; recorded, small and reversible (§4).

## 2. The two requests on `bounded` (T1, T2, T6)

| Request | Reply | Rule |
| --- | --- | --- |
| `Request.any 2 (witness? 2)` | has a result: 2 (a supplied witness) | none (Q5) |
| `Request.any 2` | unanswered: no rule of scope "no result" applies | (Q3: the value guard is not asked) |
| `Request.value 2 4` | certified: this value is excluded | `valueGuard` |
| `Request.any 4` | certified: no result at this input | `letFree(guardJoint)` |
| `value 4 4` through `AnyAnswer.toValue` | certified, same tree, same cuts | `letFree(guardJoint)` |
| `Request.value 3 2`, `Request.value 3 4` | certified: this value is excluded | `valueGuard` |
| `Request.any ⊥`, `value ⊥ 0` | unattainable | (domain) |
| `Request.any 4` with no budget | certified; budget cut at stage 0 beside it | `letFree(guardJoint)` |

`witness? x` is three lines from `graph_iff.mpr`; `exists_iff : (∃ v, Total v ∧ Derives …) ↔ x ≤ 3` is four (A2).

## 3. Decisions

| # | Decision taken |
| --- | --- |
| Q1 | Two types (F1); `Request.value`, `Request.any` as constructor-style definitions. |
| Q2 | `Absent.toExplained`, `AnyOutcome.toValue`, `AnyAnswer.toValue`, with `toValue_sound` (A1) and `toValue_isSome`; nothing builds an absence answer from a value answer. |
| Q3 | The absence reply reads only `TableChecker.absent` (roots of scope *no result*, value-free); `replyAnyAt_absent`. |
| Q4 | One shell (F1): `unattainable` is the domain failure; `noRule`/`noCertificate` the payload's; cuts beside. |
| Q5 | `Witness` (value, totality, derivation at the input) in `AnyRequest`; `Provenance.supplied` only (no round finds a witness yet); domain check first; `Absent.not_witness`. |
| Q6 | `M1Client.witness?`, `exists_iff`. |
| Q7 | `valGuard`, `valGuard_excl`, premise `le_of_resVar` (F2). |
| Q8 | A field, `TableChecker.coherent : check = none → listAll = []` (unconditional, Fable's amendment); `libTableChecker` and `ofRoots` satisfy it (A4). |
| Q9 | Both: `ofRoots_nodup` (one tree per root in the command's listing), and `Status.render` normalises by root (T5). |
| Q10 | `numB_exhaustive`, `NumSel.decode_total` (A5); the record keeps the hole binder (F5). |
| Q11 | `NamedChecker`, `libChecker`, `onTable` removed; samples kept for the command's diagnostic; live-path tests R1 T1, R2 T1, R3 T7. |
| Q12 | `admCertN_le_size` with its disclaimer (A6); counts in F3. |
| Q13 | The record interface is unchanged (one `GraphRecord` with a kind); unsupported selections refused by name; M1's `t5` stays. |

**Declared table change (Fable's ruling, P2).** The command's library is `libAV`. Certificates in pinned statuses gained `.inl`: R1Client `t5`, `t4`; R2Tests `t6_attainable`, `t6_listing`; M1Tests `f3`; and the rule lists printed by `#logic_neg_table` gained `valueGuard`, the generated names gained `q.replyAny` (rollback and registration pins count 10).

## 4. Deviations from the brief

* Requests are two types, not literal constructors of one type (F1, Fable P1).
* The number record's binder stays `holeB N.L` (F5).
* `T7`'s label-swap test is the existing command test (R1Tests T1), which already runs on the live path.

## 5. Generated, proved by hand, proposed

| Generated | Proved by hand | Proposed |
| --- | --- | --- |
| `q.reply`, `q.replyAny` (both requests), checker, query, table, spec, rules, run, claims (`#logic_neg_table`) | `valGuard_excl` (A3), `toValue_sound` (A1), `ofRoots`/`coherent` (A4), `numB_exhaustive` (A5), `admCertN_le_size` (A6) | the value guard for nested binders and for results `f y` with `f` injective (F2) |
| the readable graph and its claims (`#logic_graph`, `_sound`, `_covers`) | `M1Client.witness?`, `exists_iff` (A2, three and four lines from `graph_iff`) | a witness found by a round (`Provenance.round`, with its representation and a coverage corollary) |
| the displayed text (`#logic_neg_show`, both statuses) | | a generated `q.witness?` from `graph_iff` where the graph is a one-point form |
| | | cutting `jointFalse`'s rescans (F3: quadratic atom inspections) |

## 6. What a reader of the client can now tell

Which question each request asks (its type); that "4 at 2" is excluded by a rule (`valueGuard`), not independently; that the reply at 2 is positive with a witness. Not yet: which witness covers which answer at 2 (unchanged from REPORT-M1 F5(c)).
