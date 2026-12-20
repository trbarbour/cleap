# Task brief: step E1 (evidence and tier 2)

16 December 2026 · Drafted by Claude for Timothy Barbour, with design advice from Fable · Follows `doc/ADOPTION.md` E1, `doc/reports/REPORT-R1.md` §2.3–2.5 and `doc/reports/REPORT-S2.md` §2

## Goal and scope

A query should say what has been proved about it, what has not, and why. Today the generator proves monotonicity by a broad `solve_by_elim` search, and it emits `f.R` only for parameterless queries. Goodness is written by hand for every query (REPORT-R1 §2.5). Tier 2 preconditions have no surface. This step makes the evidence **inspectable, fixed in statement and generated**. In order, so that an implementer can stop after any part:

0. **E1.0. Capabilities and inventory.** Fixed capability statements, and a command that lists, for a query, which are proved, which are unsupported and why, its rigid callees and its axiom profile. No new proofs.
1. **E1.1. Coverage of monotonicity:** tier 2 calls, so that queries calling rigid functions get `R` (`c5.R`), and the suspended continuations `Unit → T.L` that every generated case function takes, so that a query containing a `match` gets `R` (today `e1b.L` of step S2 gets none: "type `PUnit` is not connected").
2. **E1.2. Per-construct monotonicity proofs.** Replace the global proof search with one lemma per construct, so `e2b` gets evidence under default heartbeats.
3. **E1.3. Generated goodness** (`f.L.good`, `q.good`), so that `Refining.search_exact` applies with generated hypotheses only.
4. **E1.4. `f.R` for definitions with parameters**, and the law "values survive refinement" (`MonoSem`).
5. **E1.5. Checked preconditions** for tier 2 callees (`rigidDec`, `rigidDec2`).
6. **E1.6. Instance and grounding tests:** resolved instance arguments, and a free `Bool` against an unconstrained Peano number.

E1.7, the generator emitting an `IsCase` lemma per match site (REPORT-S2, finding 2), is deferred to the next source slice, because it needs holes.

E1.0 goes first. After it, E1.1–E1.4 (generator proofs) and E1.5–E1.6 (tier 2 surface) may run in parallel. They share only the registration of `rigidDec_mono` from E1.1, which E1.0's PR should land as a one-line hook. A sibling thread is doing step R2. It edits `KicsLean/Completeness.lean` and `LawfulProbe`, so **this step doesn't touch either**. The law of E1.4 goes in a new file.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Inputs

- **Plan and design:** `doc/ADOPTION.md` E1; `doc/DESIGN.md` L13, L16, L20, L22, D20–D22, D29, D31, D32.
- **Earlier work:** `Cleap/Meta/Evidence.lean` (`monoStmt`, `monoLemmaIdents`, `emitEvidence`), `Cleap/Tests/Evidence.lean`, `Cleap/Tests/Combinations.lean` (`e2b`, `e2c`, `c5`), `KicsLean/Rigid.lean` and `KicsLean/RigidProofs.lean` (`rigidDec`, `rigidDec2`, `rigid1_mono`, …), `Cleap/Meta/Audit.lean` (A1's checks and `axiomReport`), `Cleap/Tests/OpenAnswer.lean` and `Cleap/Tests/SumTo.lean` (hand goodness: `positive_good`, `R_good`).
- **Reports:** REPORT-3i (J2, J7), REPORT-A1-audit §5, REPORT-R1 §2.3–2.5, REPORT-S2 §2 and §5.
- **Lean:** 4.25.0, core only. `lake build --wfail`, `lake test` and every check in `doc/CHECKS.md` keep passing.

## Rules

- Theorems use at most `propext` and `Quot.sound` (L13). Pin headline theorems with `#guard_msgs` on `#print axioms`.
- No `sorry`, `native_decide`, axioms or placeholder axioms. Metaprograms may use `partial def` only if they are added to check C1's explicit exemption list.
- Don't change the **shape** of generated code: S2's bridge and A1's audit pin it. New generated *lemmas* are fine. When the audit's pinned counts change, update them deliberately and say so in the report.
- A timeout is a resource outcome, never a proof failure and never silent.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| K1 | What a capability is | A fixed `Prop`, stated once in a new `KicsLean/Capability.lean`: for example `Iterates P` (refinement), `GoodAtEveryFuel P := ∀ n, Completes.Good (P.run n Supply.root)`, `Exact P` (soundness and the exhaustive coverage of `Refining.search_exact`), and `SourceLevel` (a paired theorem, S2). The generator registers a proof **name** per query and capability. It never defines a statement (L22). |
| K2 | Manual proofs | An attribute `@[logic_capability q cap]` on a user theorem whose type is definitionally the fixed statement for `q`. Registration checks it with `isDefEq` and rejects any other statement. |
| K3 | Outcomes | `inductive Outcome \| proved (thm : Name) \| unsupported (why : String) \| resources (what : String) \| internalError (msg : String)`. A heartbeat exception maps to `resources`. Tests pin the outcome kind, not the message, where the stopping point can vary. |
| K4 | Proof method | Syntax-directed: walk the generated body and apply exactly one congruence lemma per head symbol. `solve_by_elim` survives only as a leaf closer, with a small depth. The walker stops at registered lemmas of callees and never unfolds them (L16). |
| K5 | Goodness across result types | One generic goodness predicate over a shape class (or the existing `ScopeShape`), transported through `toRef`. The per-reference `KGoodN`/`KGoodB` pairs are not extended. If the generic form costs more than about a day, restrict E1.3 to `N` and `Bool` results and report it. |
| K6 | Case functions | Keep one constant per match site, and generate one lemma per site per property. No shared case combinator in this step (it would change generated code). |
| K7 | "Values survive refinement" | A new class `MonoSem` in a new file `KicsLean/MonoSem.lean`, with instances for `N.L` and `Bool.L` and the transport instance. `Refining.not_answers_of_empty` gets a hypothesis-free form under `[MonoSem α]`, in that file. |
| K8 | Precondition surface | No new syntax. A tier 2 callee whose last argument is a proof `p a` (or `p a b`) of a decidable proposition is emitted as `rigidDec` (or `rigidDec2`). Its `Decidable` instance is synthesised at generation time and checked under D31, and the source proof term is erased (D21). |
| K8′ | Revision of K8 (16 December, E1.5, on Fable's advice) | A logic definition can't prove anything about a nondeterministic argument (its placeholders are opaque), so K8's literal form only covers ground arguments. The request is **Lean's `if h : p x then f x h else failed`**: the then branch is one tier 2 call taking `h` as its last argument, the condition is the callee's precondition (up to definitional equality) on local variables, and the `if`'s own `Decidable` instance must be the one generated code finds (D31). K8's literal form (a supplied proof) is also accepted. Other `if h :` shapes are refused with a message; the general lift of `if h :` is a separate work item. See `doc/reports/REPORT-E1-tier2.md`. |
| K9 | Noncomputable deciders | Rejected when the resolved instance is noncomputable or depends on `Classical.choice` (A1's check 2 on the instance term). A dependent result type is rejected with a pinned message. |
| K10 | CI | `#guard_msgs` pins of `#logic_capabilities` for named examples, next to A1's profile pins. |
| K11 | Partial success | Evidence is kept per capability. A goodness proof that fails must not remove `q.R`, and a monotonicity failure must not hide which unit failed. |

## Theorems and tests

| Id | Statement | Part |
| --- | --- | --- |
| T0 | `#logic_capabilities q` for `q`, `positive`, `sumTo`, `c5`, `e2b`, `mixed`: one row per capability (`proved by`, `unsupported:`, `resources:`), rigid callees, axiom profile (computational and logical separately); pinned | E1.0 |
| T1 | `e2b.R` exists with no `maxHeartbeats` option; `e2c`'s override is deleted and `e2c` kept as a duplicate; a heartbeat count pinned with headroom | E1.2 |
| T2 | `c5.R` exists and `(c5.R.search 8).flags.exhaustive` by `decide +kernel`; `c5.L`'s old "failed" message becomes a real reason or disappears; S2's `Cleap.Bridge.e1b.R` and `e1p.R` exist | E1.1 |
| T3 | `q.good`, `positive.good`, `sumTwo.good` generated; the hand proofs (`positive_good`, …) agree with them by proof irrelevance; one `Refining.search_exact` application with only generated hypotheses | E1.3 |
| T4 | `sumTo.R : N → Refining N.L` generated; `SumTo.covers_iff` restated over it | E1.4 |
| T5 | `Refining.not_answers_of_empty` without its hypothesis under `[MonoSem α]`; R1's `cyclic` absence re-derived from it | E1.4 |
| T6 | Preconditions, on a division by a positive divisor and on `Nat.sub` with `b ≤ a`: a positive ground call equals the embedded result; a negative call is `fail`; under a shared choice that holds both (`let c := coin; …`), only the bad branch fails; fuel 0 gives `narrowingCut` and not exhaustive | E1.5 |
| T7 | Instances, each pinned as accepted with the right answers or rejected with a message: a noncanonical `OfNat`, a local non-default `Mul`, and a `BEq` that disagrees with `=` (answers follow the instance, not equality); and one case where two instances unfold to the same term and are accepted | E1.6 |
| T8 | A rigid identity on a free `Bool` exhausts, while one on a free `N` reports `narrowingCut` at every tested fuel, with a theorem that no fuel exhausts it; `fail` against `cut` checked in both argument orders | E1.6 |
| T9 | A deterministic unsupported example (`mixed` over the unconnected `T`) reports `unsupported`; a forced `resources` outcome under a tiny `maxHeartbeats` | E1.0, E1.2 |

## Acceptance criteria

- [ ] `lake build --wfail` and every check pass.
- [ ] T0–T9 for the parts done, with axioms pinned.
- [ ] `doc/TRACE.md` gains a section for E1 (the next free number when it merges).
- [ ] `doc/reports/REPORT-E1.md` is written.

## Out of scope

- Source-level capability beyond reporting it as `unsupported: no bridge` (except S2's queries, which may register their paired theorems), and exactness for pair results (R2).
- Holes in `IsCase`, the generic sound and complete lemmas of J3, and `need` bounds (the next source slice).
- Changing the shape of generated code, including D31's closed specialisation.
- Fairness (F1) and native numerals (D9).

## Risks

- **Heartbeats.** The cost is probably the size of the `solve_by_elim` search, but that is unmeasured. Profile `e2b` first to see which unit dominates. `aliasH` and `forward` take function arguments, so continuation and closure monotonicity are the likely cost.
- **Proof size.** The conjunction-packed group theorem grows with the number of units. Use its projections, and never unfold callees.
- **Nondeterministic timeouts.** Pin kinds only (K3).
- **Rollback in `emitEvidence`.** Keep partial success per capability (K11).
- **Instance checks.** `rebuiltMismatch` compares at default transparency, so instances that unfold to the same term pass. That is D31's intended reading; pin one such case (T7). `Decidable` instances go through the same check.
- **Goodness quantifies over supplies and scopes.** The group induction must generalise both, as monotonicity already does for supplies.

## What to report back

`doc/reports/REPORT-E1.md`: status per part and test, with pinned axioms; design findings, especially where K1–K11 proved wrong; choices made; proof cost and heartbeat measurements before and after E1.2; and what the next source slice needs from the evidence layer.
