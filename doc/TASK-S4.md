# Task brief: step S4 (from a source answer to a run: the premises discharged, then Q26 for `t6`)

17 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-B2-P1-U1.md` §1 and items 2 and 3 of its order, `doc/reports/REPORT-U1-run.md` (F3, F5–F8), `doc/reports/REPORT-P1.md` (F10), and `doc/DESIGN.md` D12, D36, D39, D40, L15, L19, L24, Q20, Q26

## Goal and scope

Step U1 proves that a run witnesses a branch, starting from a joint derivation and four premises: a non-empty log, an exact leaf store, a model of it, and one branching bound for all later terms (`run_witnessed`, `run_stream`, `run_stream_stop`). Its generated example still takes the bound as a hypothesis (`z7_run`), and gets its holding valuation from a search that had already succeeded (`exists_holding`).

This step makes the guarantee start at the source. The public statement has two parts (Q26):

- **coverage.** For every total source observation of a supported query, a run eventually produces a candidate whose relation contains that observation under one coherent, well-typed valuation; or it stopped earlier at an exhaustive snapshot that covers it.
- **certificate.** Every model a client is shown is justified under one valuation that also gives the instance.

Coverage is not enumeration. A candidate with a residual constraint that allows 0 and 1 covers 1 even if the solver returns 0 at every round. Nothing here promises that every ground model is printed.

The step has two halves. Half A (parts A1 to A4) discharges the premises of U1. Half B (parts Q1 to Q4) proves Q26 on two queries. Parts, in stop order:

- **A1** The model premise, from the holding valuation.
- **A2** The exact store for every valid branch.
- **A3** A generated bound on alternatives; `z7_run` with no hypothesis.
- **A4** The generator's missing emissions: `LawfulBProbe` by transport, and typing of atom programs.
- **Q1** From semantic success to a finite joint derivation.
- **Q2** Q26 for `t6`.
- **Q3** The empty log: a plain alternative beside a constrained one.
- **Q4** The certificate for entries of the witness stream.

Two tasks run beside this one:

- `doc/TASK-V3.md` adds modules under `Cleap/Bridge/` for the `let` rule;
- `doc/TASK-P2.md` edits `Cleap/Meta/Connect.lean` and the product typing. It waits for A3 and A4 to merge, since those edit `Connect.lean`, `Typing.lean` and the lifter.

You may edit `KicsLean/ExactStore.lean`, `AtomTheory.lean`, `BranchSearch.lean`, `LocalDiscovery.lean`, `IndexedRounds.lean`, `Transport.lean`, `Cleap/Meta/Connect.lean`, `Typing.lean`, `Lift.lean`, `Cleap/Bridge/T6Joint.lean`, `Cleap/Tests/RunGenerated.lean`, add modules beside them, and add tests. Don't change the statements of `run_witnessed`, `run_stream`, `run_stream_stop`, `local_discovery`, `covers_step`, `branch_witnessed_model` or `t6_joint_paired`; add beside them.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## What was checked before this brief

- **The model premise is redundant** (read on `main` at `468329d`). `closed_no_truth` takes a coherent valuation that satisfies the map and makes the log true, and builds a model of `E.atoms ++ A.toAtoms` from it (`exactStore_sound`, `AtomLog.true_iff`, `models_congr`) before deriving its contradiction. A1 factors that out.
- **The store conjecture survives a test** (run on Lean 4.25.0 at `468329d`). Over two number roots, their fields to depth two, and every map of zero, successor and alias decisions on those five IDs, 219 maps are scoped and compatible; with every list of scoped number IDs as the log's columns that is 3,896 cases, and `exactOK` holds in all of them. The test asks for no acyclicity, so alias cycles are included. This is evidence, not a proof.
- **`CtorOK` at a number ID allows only zero and successor**, and `AliasOK` asks both ends for the same type code (`KicsLean/Sorts.lean`). Those are the two facts A2's induction along a chain needs.
- **Goodness and typing don't exclude a key clash** (found by Codex on this brief's PR; run on Lean 4.25.0 at `468329d`). With `k` one guard key, the term

  ```lean
  def t : N.L := .guard k (.atom ⟨[], 0, .le⟩) (.guard k (.atom ⟨[], -1, .le⟩) .zero)
  ```

  posts two different true atoms under `k`. `semA σ t` is `value 0`, since the joint meaning ignores keys. `searchP` returns no candidate and one refusal, `clash` at `k`. `N.L.Good.guard` asks nothing about keys, and `ConstraintOK` accepts every atom. So a derivation doesn't follow from success for good, typed terms alone, and T8 below takes key consistency as a premise of its own.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| T1 | The model | A positive lemma: a valuation that is coherent, satisfies the map and makes the log true gives `Models (envAt σ E.cols) (E.atoms ++ b.log.toAtoms)`. A corollary of each run theorem drops the model premise. The parameterised forms stay, for a client with a smaller model and so a better radius. |
| T2 | The store | `b.Valid S → ∃ E, exactStore S b.map b.log.cols = some E`. It is about construction, and holds for an unsatisfiable branch too. It makes no claim about an arbitrary list of columns. |
| T3 | Its proof | Three facts. Validity gives scope and the number type code for logged references, and `cols` has no repetition. Along `chainF`, an alias keeps the type code and a successor's field is a number, by compatibility. The interned set is closed: a chain of fuel `N + 1` over a map of length `N` that still has an outgoing edge at its last position has repeated a position, so the next ID was already interned. No acyclicity and no model are used. |
| T4 | After T2 | An unresolved label for want of a store, on a valid branch, is an invariant violation. Keep the label and give it a reason for unchecked boundaries. Don't add a new normal outcome for users. |
| T5 | The bound | The generator proves, by the walk that proves goodness, a bound on the length of every list of alternatives a probe can request: narrowing, continuations and callees included, and carried through the induction on fuel for a recursive group. One generic lemma turns it into `BBranching`. The bound counts alternatives, not fields. Two first. |
| T6 | Its quantifier | `BBranching` quantifies over all branches. Prove that form. If only reachable maps can be bounded, say so and state which consumer theorem would change; don't change it in this step. |
| T7 | Emissions | The connection emits `LawfulBProbe` for a lifted type, under the assumptions of the hand proof in `RunGenerated.lean`. The typing walk gains the lifted wrapper rule for an atom: reduce `toRef (ofRef …)`, then `linAtom_typed`. One hand-proved typing fixture stays. A typed Boolean result is not a proof that no post is refused. |
| T8 | The derivation | From `semA σ t = .value v` on a good, typed term, a finite `JDerivation` under the same `σ`. `covers_step` gives a value, a holding child, or a refusal. Exclude refusal in two parts. A demanded post has live number references under a branch that holds. And a reused key keeps its payload: this is **key consistency**, an invariant of the term that goodness and typing don't give (see the clash example above). State it as a predicate on terms (every guard that can be demanded on one path under a key carries the payload first posted there; distinct keys at distinct guard sites is the simple sufficient form), take it as a premise of E8 and E9, and prove it for the supported fragment from the lifter's allocation of keys from the supply. Then prove the path ends, by a measure on the successful evaluation that each step lowers: the demands it makes, posts and binding decisions included. |
| T9 | No shortcut | The valuation and the path come from the source side: completeness of the pairing (`CmpF`), then T8. No fact from a concrete successful search is used to obtain them. A search may only appear as the thing proved about. |
| T10 | Coverage | The statement keeps the observed first coordinate explicit. One candidate may cover both observations of `t6`. The witness's model need not be the observation. |
| T11 | The empty log | A leaf with an empty log is witnessed without the solver. It gets its own run statement, with no store and no model, so that a query classified joint keeps the guarantee for a plain alternative. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| E1 | The model lemma (T1); `run_witnessed`, `run_stream` and `run_stream_stop` each with a corollary that has no model premise | Required |
| E2 | Typing of interned IDs along a chain; closure of the interned set | Required for A2 |
| E3 | **The store theorem** (T2) | Required for A2 |
| E4 | The run corollaries with neither the model nor the store premise, for a derivation (whose leaf is valid by `JPath.valid_end`) | Required for A2 |
| E5 | The generic lemma: a bound on alternatives gives `BBranching` | Required for A3 |
| E6 | `z7_run` with no hypothesis, its bound generated | Required for A3 |
| E7 | `LawfulBProbe` by transport, emitted; `z7`, `t6`, `twoGuards` and `gq` typed by the generator | Required for A4 |
| E8 | No refusal along a holding path of a good, typed, key-consistent term (T8, first half); key consistency proved for `t6` and the mixed query, generated or by hand, and the report says which | Required for Q1 |
| E9 | **Derivation from success** (T8), for a good, typed, key-consistent term: `semA σ t = .value v`, with `σ` coherent and well-typed, gives `d`, `b` and an instance of a `JDerivation S t σ d b a` whose value `a` has `v` as an instance under `σ` | Required for Q1 |
| E10 | **Q26 for `t6`.** For each of `(1, 0)` and `(2, 1)`: from the source observation, there is a stage from which every round of the reference schedule has a witnessed candidate whose branch holds under a valuation that decodes the first ID to the first coordinate and gives the second as the instance. Every premise discharged; no hypothesis left but the source observation | Required for Q2 |
| E11 | With stopping on, E10 or an earlier exhaustive snapshot that covers the pair | Required for Q2 |
| E12 | A query `one ? (constrained)`: both the plain answer and a constrained one are covered by a run, the plain one through T11 | Required for Q3 |
| E13 | The certificate for a stream entry: one valuation gives `ModelCert` on the log's columns and the instance, through `searchIStages_present` and `searchP_witnessed_model` with the same valuation; the empty log directly, with `m = []` | Required for Q4 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| K1 | The brute-force test of this brief, kept as a regression | No scoped, compatible map with scoped number columns fails `exactOK` |
| K2 | An unsatisfiable valid branch (`x = 0` and `x ≥ 1`) | Its store is built; the branch is refuted or unresolved, never refused for want of a store |
| K3 | A branch that is not valid: a logged column of pair type | No store; outside E3's premise, and reported with the defensive reason |
| K4 | A generated query with a choice of three alternatives | Its generated bound is 3, and the run theorem applies with it |
| K5 | `t6` under the reference schedule, stages listed | A witnessed candidate from some stage; the mutant `t6M2` is not covered at `(1, 0)` |
| K6 | For K5's candidate: the returned model certifies an instance consistent with one of the two pairs, and the numbers `(2, 0)` are rejected by the certificate | A test that looked only at the returned model would reject a correct residual answer; one that looked only at the projections would accept the mutant. Pin both observations |
| K7 | E12's query with the constrained alternative unsatisfiable | The plain answer is still covered and witnessed; the run is exhaustive |
| K8 | A query whose successful path passes a guard that reuses a key with the same payload | No refusal; E9 applies |
| K9 | The clash example above, pinned: a value under `semA`, no candidate, one `clash` refusal | It is good and typed and not key-consistent, so E9's premise fails for it and nothing else does |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned; new modules on the migration list.
- [ ] A1: E1. A2: E2–E4, K1–K3. A3: E5, E6, K4. A4: E7.
- [ ] Q1: E8, E9, K8, K9. Q2: E10, E11, K5, K6. Q3: E12, K7. Q4: E13.
- [ ] `exists_holding` in `RunGenerated.lean` is no longer used by `z7_run`, or the report says why it still is.
- [ ] `doc/TRACE.md` gains section 53. `doc/reports/REPORT-S4.md` is added.

## Out of scope

- Enumeration of every ground model, and any fairness law for it.
- Q26 for recursion, calls and checked conditionals. `t6` and the mixed query are the first fragment; the report says what the next one needs.
- Capsules, and projection of private variables in both directions (D36). They follow this step.
- Weakening the branching bound to visited prefixes.
- Products (`doc/TASK-P2.md`).

## What to report back

In `doc/reports/REPORT-S4.md`: the status of each criterion and theorem; **design findings** against Q26, D36, D40, Q20 and T1–T11, with evidence (this matters most). In particular: the form of key consistency, whether the generator can emit it, and whether `Good` should carry it; the measure that makes the path end, and whether it is general or special to this fragment; whether E3 needed anything of `WellScoped` beyond scope of keys and targets; whether the bound on alternatives can be generated for callees with a supplied bound; what E10 needed that a general theorem for the atom fragment would also need; and whether the two-part public guarantee should become a registered capability. Don't edit `doc/DESIGN.md`; propose changes in the report.
