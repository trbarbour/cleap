# Task brief: step C1, first slice (checked constraint steps, one theory, the first `undecided`)

16 December 2026 · Drafted by Claude for Timothy Barbour, with design advice from Fable · Follows `doc/ADOPTION.md` C1, `doc/DESIGN.md` L12, L17, L18, D12–D15, D23–D25, D33, Q8, and `doc/reports/REPORT-F1.md`

## Goal and scope

ADOPTION's C1 covers constraint solvers, capsules (Curry's set functions), ordered collections, parallel search and optimisations. That is DESIGN's prototype steps 7–9 plus optimisations: several units, not one. This brief is its **first slice**: write a model relation for linear integer constraints, prove the checker laws for derivation, splitting, closure and model validation, drive an untrusted solver through a checker, project where it is exact, and attach constraints to a query's answers so that a timed-out branch is kept and reported `undecided` (D12's first producer). It also pins today's multiplicity and order behaviour as exhibits, and writes the review of D23–D25 that capsules need before they start.

What exists (checked against the code):

* `Constraint.atom (a : Unit)` (`KicsLean/Core.lean`) is a stub: `checkConstraint D (.atom _) = .bad`, `Constraint.holds σ (.atom _) = false`, and about ten proofs discharge the case vacuously. `Flags.undecided` has no producer, but `Flags.exhaustive` and F1's stop rule already require it false.
* A search node is a bare `DecisionMap`; D13's `Branch` (map, atom log, solver caches) does not exist. Changing the node type would touch most proved search code.
* `Refining.search_complete` covers every `σ` it is given, so a filter on answers by extra constraints inherits exactness.
* Lean core's `Rat` lemmas depend on `Classical.choice`; core `Int.Linear` is partly classical and tied to `grind`. `omega` stays within `propext` and `Quot.sound` on the goals tried.

Deferred units, in order: **C2** capsules (after Tim decides the review), **C3** atoms inside the search (the `Constraint.atom` payload and the search node: a large change with its own design debate), **C4** parallel search (D25), **C5** more theories (rationals, disequalities, cutting planes, Omega projection, CHR).

Parts, in stop order:

* **C1.R. Review** `doc/REVIEW-D23-25.md`: doc-only, gates nothing here, gates C2.
* **C1.0. Vocabulary.** `Lin` (linear expression over `Int`, variables numbered by `Nat`, K3), `eval`, `Atom` (`le p`: `p ≤ 0`; `eq p`: `p = 0`), environments `Nat → Int`, `Models ρ Γ`, `Step` (derive, split, close, each with a certificate), `Verdict`, `Residual` (hidden variables and a store, meaning ∃ hidden).
* **C1.1. Checker laws.** Derivation by a signed combination (non-negative on inequalities); closure by a combination that is a positive constant; split `x ≤ c ∨ x ≥ c + 1`; model validation by evaluation. Stretch: divisibility closure (the certificate gives `g`; the checker tests `g ∣ aᵢ` and `¬ g ∣ b`).
* **C1.2. Checked driver.** `solve fuel solver Γ : Tree` with leaves `closed`, `model m`, `unresolved Γ'`; one theorem for every solver (D14). A small untrusted solver for the tests.
* **C1.3. Projection and an optimisation.** Exact elimination through a unit-coefficient equality, with its law; `none` otherwise, the residual kept. Removal of an entailed atom, with its effect precondition and the counterexample without it.
* **C1.4. Bridge.** A constrained query: a refining program plus atoms over its Peano-sorted root IDs. Answers are classified by the driver: closed answers dropped, checked models confirmed, unresolved answers kept and labelled, setting `undecided`. Soundness and exactness.
* **C1.5. Observation exhibits** (tests only).
* **C1.6. Documents:** DESIGN, TRACE, `doc/reports/REPORT-C1.md` in ADOPTION's completion-record format.

Suggested PRs: C1.R with C1.0–C1.1; C1.2–C1.3 with C1.5; C1.4 and C1.6. If time runs out, stop in that order, but do C1.5 no later than after C1.3: it is cheap and the review needs it.

## Rules

- Theorems use at most `propext` and `Quot.sound`, pinned with `#guard_msgs` on `#print axioms`. Checker and driver definitions are axiom-free and structurally recursive (on fuel or lists).
- No `sorry`, `native_decide` or axioms. Check C1's forbidden words apply in comments; write "unfinished" or "incomplete" for collections and models.
- New files only. No edit to `Core.lean`, `Search.lean`, `Meaning.lean`, the F1 files or the shape of generated code. New modules go in the root import and in `scripts/check-classical.sh`.
- Numbers are found by `#eval` and pinned by `decide +kernel`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| K1 | Model relation | `Models ρ Γ := ∀ a ∈ Γ, a.holds ρ`, `ρ : Nat → Int`, written before any checker (L17). A residual means ∃ over its hidden variables. |
| K2 | First theory | Linear integer constraints; naturals are integers with `-x ≤ 0` asserted by the bridge. Not D15's rationals: ADOPTION's test is over naturals, and core `Rat` lemmas need `Classical.choice`. Recorded as a deviation in DESIGN. |
| K3 | Representation | Own `Lin`, with variables numbered by `Nat` and a dense coefficient list (as built: a polymorphic `Lin ν` needs finite maps whose lemmas are not choice-free in core; the bridge numbers its variables). Core `Int.Linear` is not the base. |
| K4 | Trust | Solvers are untrusted functions; only the checkers are proved. A rejected step, an `unknown` verdict or exhausted fuel gives an `unresolved` leaf, never `closed`. |
| K5 | Driver theorem | For every `ρ`: `Models ρ Γ ↔ ∃` a leaf that is not closed whose store `ρ` models. A `model` leaf carries a checked model; all leaves closed means no model. No hypothesis on the solver. |
| K6 | Budget | One fuel counter per branch (D14). |
| K7 | Step features left out | Fresh variables and removals (D13): named gap. |
| K8 | Projection | Exact only through a unit-coefficient equality, by substitution, keeping the eliminated variable's sign atom. Otherwise `none` and the residual is kept (Q8). No Fourier–Motzkin over integers: it is not exact. |
| K9 | Where atoms attach | At the query, on answers, in new files. Atoms inside `guard` wait for C3; `Constraint.atom` stays a stub. |
| K10 | Coverage with atoms | `CoversC r Γ v`: one coherent `σ` with `σ ⊨ a.map`, `Instance σ a.value v` and `Models (envOf σ) Γ`, over the original atoms. |
| K11 | Flags | `undecided` iff some kept answer has an unresolved leaf; such an answer is reported, labelled, and never used for absence or the early stop. |
| K12 | Confirmed answers | The solver's model is checked against the translated store. Lifting it to a coherent `σ` that satisfies the map is a stretch; otherwise per example, with the general lemma a named open item. |
| K13 | Solver allowance | A separate parameter, not a field of F1's `Stage`. |
| K14 | Optimisation | Removal of an atom entailed by the rest, precondition a checked derivation; preserves `Models`. No multiplicity-changing optimisation before the review. |
| K15 | Observation | `CoversC` only. Counts, order, flags and node counts are not preserved (D33); exhibits pin present behaviour as not promised. |

## Theorems and tests

| Id | Statement | Part |
| --- | --- | --- |
| T0 | `eval_add`, `eval_scale`; checkers depend on no axioms | C1.0 |
| T1 | Derivation law; from `x = y + 1`, `y ≥ 0` derive `x ≥ 1` | C1.1 |
| T2 | Closure law; `{x ≥ 1, x ≤ 0}` closed; stretch `2x − 2y = 1` | C1.1 |
| T3 | Split law, with an example | C1.1 |
| T4 | Model law; a model of `{x = y + 1, y ≥ 0}` | C1.1 |
| T5 | False certificates: a bogus close of `{x ≥ 1}` rejected; the model `x = 0, y = 0` of `x = y + 1` rejected; a negative multiplier on an inequality rejected, and the mutant checker without the sign test derives a false atom | C1.1 |
| T6 | The K5 theorem; a solver that always says "close" yields only unresolved leaves; fuel 0 and `unknown` yield unresolved; the test solver closes or models the examples | C1.2 |
| T7 | `{x = y + 1, y ≥ 0}` projected on `x` holds iff `1 ≤ ρ x`; the mutant that drops atoms mentioning `y` fails the law; `x = 2y` gives `none` and the residual keeps `y` | C1.3 |
| T8 | Entailed-atom removal preserves `Models` given the certificate; without it, the T7 mutant is the counterexample | C1.3 |
| T9 | Bridge soundness; exactness when exhaustive with nothing unresolved | C1.4 |
| T10 | A free `x` with atoms `x = y + 1`: coverage `{n + 1}`, as R1's `positive` reaches by binding | C1.4 |
| T11 | `x + y =:= 2 &> x` with atom `x ≥ 1`: the answer 0 is dropped; coverage `{1, 2}` | C1.4 |
| T12 | Solver fuel 0: every answer kept and labelled, `undecided`, not exhaustive, no absence claim; with enough allowance the same query is exact | C1.4 |
| T13 | Exhibits: `zero` against `zero <|> zero` (same `Covers`, 1 against 2 answers); swapped branches (same `Covers`, reversed order); a repeated fuel round adds no answer; value-level deduplication of two residual answers with stores `{x ≥ 1}` and `{x ≤ 0}` loses coverage | C1.5 |

ADOPTION's capsule and parallel tests (an outer choice shared with a capsule, an unfinished inner search, counts and order where promised, worker completion order) are named open in TRACE for C2 and C4.

## Acceptance criteria

- [ ] `lake build --wfail`, `lake test` and every check pass.
- [ ] T0–T13 for the parts done, with axioms pinned.
- [ ] TRACE gains a C1 section; DESIGN updated (D12 producer, D13–D15 status, K2's deviation, Q8).
- [ ] `doc/reports/REPORT-C1.md` and `doc/REVIEW-D23-25.md` are written.

## Out of scope

Atoms in `guard` and the `Branch` node; fresh variables and removals in steps; disequalities, rationals, cutting planes, Omega or Fourier–Motzkin projection; native numbers (D9), nonlinear terms (D16), CHR; capsules, collection APIs, parallel search; changing `Refining.search`, `Stage` or the default schedule; generator changes.

## Risks

1. **Normalisation** ("all coefficients cancel, so the value is the constant"): keep certificates checked by evaluation at symbolic environments where possible; fallback an insertion-sorted normal form.
2. **Translating atoms through a map** (`x` resolves to `succ^k (hole j)`): restrict to root IDs of Peano sort.
3. **Lifting a model to a valuation** (K12): fallback per example.
4. **`omega`'s axiom profile** on harder goals: pin every headline theorem.
5. **Open PRs 47 and 51**: new files only, so conflicts are confined to the root import and the script list.
6. **Scope creep** into a general solver: the solver is test support.
7. **Kernel `decide` cost** on driver trees: two or three variables.
