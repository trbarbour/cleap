# Report: step NEG3 (what a complement is: observations, declared evidence, three implications)

19 December 2026 · brief: `doc/TASK-NEG3.md` · design: `doc/NEGATION.md` (unit NEG3), `doc/DESIGN.md` D43, `doc/REVIEW-S11-V12-G1-P12-E6.md` (G1, item 4) · code: `KicsLean/Complement.lean` (new: the specification, runs, the three claims, the strong claim as a theorem, the exact split, complements, validity and displays), `Cleap/Meta/NegClaim.lean` (new: `@[logic_neg_claim]` and `#logic_neg_claims`) · tests: `Cleap/Bridge/NEG3Complement.lean` (T1–T7, E2–E5) · wiring: `import KicsLean.Complement` in `KicsLean.lean`, `import Cleap.Meta.NegClaim` in `Cleap.lean`; one runtime and one generator line in `Cleap/Meta/Inventory.lean`, one example line in `Audit/Inventory.lean`; the test module imported by `Cleap/Bridge/AuditAll.lean`; the three files listed in `scripts/check-classical.sh` · trace: `doc/TRACE.md` §107 · review during the step: none needed

**Status: complete, NEG3.1 to NEG3.6.** No statement of NEG1, NEG2, G1 or G2 changed; `KicsLean/Graph.lean` was not edited (the brief allowed additions; none were needed). Every theorem of `KicsLean/Complement.lean` depends on no axiom. In the tests, E3 and E4 (`negRun_complement`, `atom_exactSplit`, `probeRun_not_exact`) and E2 (`open_predicate`) depend on no axiom; `t5_no_coverage` and `t7_cut` on `propext`; `t3_hiding_refused` on `propext` and `Quot.sound` (from G1's `succFree_graph`). No classical axiom anywhere; `omega` and `simp` were avoided in these proofs because they bring `Classical.choice` back in.

## 1. Decisions, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| D1, NEG3.1 | Done. `Spec.obs : γ → Prop`. Every claim quantifies over it. A run (`Run S s`) carries `obs_full`: each full result's value is an observation, so a negative search is never asked for, and never returns, a value outside `O` (`Run.obs_of_rel`). `NegSound.not_graph` needs no observation premise for this reason. | `KicsLean/Complement.lean` |
| D2, NEG3.2 | Done. `structure Spec γ`: domain, interface, graph (invariant), `obs`, `negEv` (invariant), `negEv_excl : obs v → negEv ρ v → ¬ graph ρ v`. A request is a sign; `Spec.query S s` is the G1 query of that sign, with the specification's graph by construction. A run is `Run S s`, so a run of one specification can't be checked against another's graph (T6, type error pinned). | same |
| D3 | Done. `NegSound r` (R⁻ → E⁻, at full valuations, moved to public ones by `NegSound.negEv`), `NegCoversRules r` (E⁻ → R⁻ on observations and public valuations), `RefComplete S` (¬G → E⁻). Three definitions; three registrations with `@[logic_neg_claim negSound|coversRules|refComplete S]`, which checks the head and the specification of the statement by `isDefEq` and refuses anything else (wrong kind pinned). `IsComplement r` bundles the three and registers as `complement`. | `KicsLean/Complement.lean`; `Cleap/Meta/NegClaim.lean` |
| D4, E1 | Done. `RefutesAll r` (¬G → R⁻, the literal dual of `PosCovers`) is defined once, documented as not coverage, and concluded only by `refutesAll_of` (from coverage of the rules and refutation completeness). Conversely `refComplete_of_refutesAll`: a sound run meeting the strong claim makes the rules complete. `#logic_neg_claims` shows it as derived only when both premises are registered. | same |
| D5 | Done. `Spec.ofComplete A q obs`, negative evidence `¬ q.graph`; with the default `obs` its evidence is `graphEvidence A q v` by `rfl` (`evidence_ofComplete`). | same |
| D6 | Stated, not built. `Spec.noResult S negEv`: a specification over `Unit` whose graph is `∃ v, obs v ∧ graph ρ v`, with its own declared negative evidence. | same |
| D7 | Done. `NegSound.excl_branch`: a sound negative run of a union excludes every branch. T4: the complement of `x ≤ 1` registered as a complement of `x ≤ 1 ∨ x ≥ 5` is refused with the reason (pinned); the same results taken as a run of the union are not sound (`lowAsBand_not_sound`). | `NEG3Complement.lean` §D7 |
| D8 | Met. No definition mentions `ClosedUnderGlue`; no proof here merges. | — |
| D9, NEG3.6 | Done. `Valid S s res`: full, about an observation, and `sat` implies its sign of the graph. `Display`: valid answers, gapped diagnostics, a remainder marked `Gap.incomplete`; `Display.rel_answers` (only answers enter a relation) and `Display.resultsSound`. | `KicsLean/Complement.lean` |
| D10 | Met. A cut is G2's event beside the results; `Run.ofReport` takes the results only. | same; T7 |
| E2, T1 | Done. `openSpec` (`G`, `E⁻` false): the empty run is negatively sound and covers the rules; `RefComplete` and the strong claim are false (`open_predicate`); no sound run meets the strong claim (`open_no_strong`). Listing pinned. | `NEG3Complement.lean` §NEG3.4 |
| E3 | Done, for every atom `x ≤ c` and `x ≥ c` over the public root `[0]` and every domain: `Lin.compl` is the checked procedure (`Lin.compl_some`, `compl_none`), `negRun_complement` gives all three claims, `negRun_refutesAll` the strong one. | §NEG3.5 |
| E4 | Done. `ExactSplit p n` (a property of the positive and the negative run together) holds for the atom (`atom_exactSplit`). The enumeration `probeRun` (refute `x = n` for `n < k`) is negatively sound and neither exact nor covering (`probeRun_not_exact`, `probeRun_not_covers`, at a root holding `5`). | §NEG3.5 |
| E5, T5 | Done. `x ≤ 1`; the validation `validEq` is exact (`valid_iff`). The display `t5` shows `x = 0`, marks `x = 1` as the remainder; `x = 2` fails validation (`t5_bogus`). `t5_answer`, `t5_open` (no answer at `1`, where the graph holds), and `t5_no_coverage`: G1's `PosCovers` fails although every shown answer is valid. | §NEG3.6 |
| T2 | Done on `succFree`, observations the total values: `⊥` is no observation, `¬G` holds at it, no run of either sign answers at it, and the dual quantified over all values would be violated by every run (`t2_partial`). | §NEG3.1 |
| T3 | Done. `t3` answers `(2, 4)` negatively (`t3_sound`, `t3_answer`); `(2, 3)` is in the graph (`t3_hiding_refused`), so no statement "no result at 2" follows (`t3_not_absence`); `t3` as a run of `Spec.noResult` is a type error (pinned). | §NEG3.1 |
| T6 | Done. Pinned type error; the two requests of `sf` share the graph by `rfl`. | §T6 |
| T7 | Done. A negative round with the witness `x = 7` and a budget cut: the cut is visible, the witness answers and is sound; at `x = 5` there is no answer, E⁻ holds and `G` doesn't, so the round doesn't cover the rules (`t7_cut`). | §D10 |
| Criterion 2 | Met: `doc/NEGATION.md` not edited; §3 proposes changes. | — |
| Criterion 3 | Met trivially: nothing is generated. The test module is imported by `AuditAll` all the same. | — |

## 2. Design findings

**F1. `E⁻` as a relation on valuations, defined from decoded public values.** As G1 found for the graph (REPORT-G1 F1), the statement is best on valuations: it uses NEG2's `Interface`, `Agree` and `Public` unchanged, the answer relation is on valuations, and a capsule will need the same shape. Every `E⁻` written here reads only the decoded public root (`xAt [0]`, or `¬ graph` for complete rules), and its invariance is a field. A relation on decoded values would remove that field and push decoding into every claim; it would also not fit G1's `answersAt`, whose answers are predicates on valuations. *Proposal:* keep valuations; define `E⁻` through the decoder, as G2 defines `numGraph`.

**F2. `O` belongs to the specification, and the run carries it.** A predicate `obs` in the specification keeps G1's `Result γ` and `answersAt` as they are; the run's field `obs_full` makes "a negative search never returns a value outside `O`" a typing obligation discharged once per run, not a premise of each claim. Indexing the result type by `{v // obs v}` would make `obs_full` automatic but change `Result γ`'s parameter for every client, and the positive side of G1 has no use for it. For numbers `obs = Total` and the obligation is trivial (`Total.ofNat`).

**F3. "No result at ρ" needs a closed-world premise.** `Spec.noResult` is easy to state; its `E⁻` is the hard part. For `succFree` it would say that no total value is derived at `ρ`, a statement about every derivation of the body, and a negative search could establish it only by exhausting the private witnesses: the stopping/exhaustive snapshot of B3's coverage, at the public valuation. Private witnesses must stay existential (the review's point), so `E⁻` here is a universal over them; no rule in the source semantics produces that today. This is NEG6's ground (quantifiers), not NEG3's.

**F4. The exact split needed no schedule fact, because its negative side is a checked procedure.** `atom_exactSplit` follows from `Lin.compl_some` alone. Had the negative answers come from the search, coverage of the rules (E⁻ → R⁻) would be a coverage claim of the negative request and would need the same schedule facts as positive coverage (resource growth, leaf progress), at the public environment. The split itself is a property of a pair of runs; it is stated apart from soundness (`ExactSplit`), and the enumeration `probeRun` shows a sound run that splits nothing.

**F5. Registration is small and separate from the capability table.** The three claims are about a named specification, not a `@[logic]` query, so they don't fit `Cleap/Meta/Capability.lean`'s rows (keyed by query) without a negative request of a query, which doesn't exist yet. `Cleap/Meta/NegClaim.lean` records theorem names in its own extension and checks each statement's head and specification. When a `@[logic]` query gets a generated negative request, these should become capability rows of that query, and the registry should go.

**F6. Validity and coverage, at the level of a display.** D9 needed nothing from the search: a `Display` is a value whose answers carry their validity proofs, and the remainder is a list of results marked `Gap.incomplete`. `t5_no_coverage` is the warning the review asked for: a display of valid answers with a visible remainder supports no coverage claim of either sign. The validator for residuals `x = n` is decidable and exact (`valid_iff`); a general residual has no such check, and an uncertified one can only be a diagnostic.

## 3. Proposals for `doc/NEGATION.md` and `doc/DESIGN.md`

1. (D3, F4) `doc/NEGATION.md`, NEG3: replace "certify arithmetic complements" by the three claims (negative soundness, coverage of the rules, refutation completeness), with the strong claim derived, and "exact split" defined on a pair of runs.
2. (F2) D43: a specification carries its observation domain; claims of both signs quantify over it; a run's full results are observations by construction.
3. (F1) D43: declared negative evidence is a relation on valuations, invariant under agreement on the interface, defined from decoded public values.
4. (F3) `doc/NEGATION.md`, NEG6: "no result at ρ" is a request of its own whose evidence is universal over private witnesses; it needs an exhaustive snapshot at the public valuation.
5. (F5) When a query gets a negative request, register the three claims as its capability rows and retire `@[logic_neg_claim]`.

## 4. Brief and design disagreements

- None of substance.
- E3 allowed answers "from a search or a checked procedure"; a checked procedure (`Lin.compl`) was used, and F4 says what a search would need.
- D2 asks for E⁻ → ¬G on `O`; the field holds at every valuation, not only public ones (stronger only in `ρ`, and free for every example).
- The domain is a field of `Spec` (not a parameter of each claim, as in G1), so that the positive and the negative request can't be checked on different domains either. Small and reversible.
