# Task brief: step R1 (open answers and a negative control)

15 December 2026 · Drafted by Claude for Timothy Barbour, with design advice from Fable · Follows `doc/REVIEW-24-36.md` §1, §2 and §6, and `doc/ADOPTION.md` R1

## Goal and scope

Step 3i proved an exact theorem about a query whose answers are ground. This step proves the feature that most distinguishes a logic language from a bounded generator of values: **one finite answer stands for infinitely many solutions** (L17). It also proves that a constraint can establish absence. In order:

0. **Pin the cross-sort counterexample.** This records in CI the gap that step R2 will close (L14, D28).
1. **`positive`.** A generated query with one residual answer whose instances are exactly the positive numbers.
2. **A negative control that needs the constraint.** `x =:= succ x` is exhaustively empty, and a starved run claims nothing.
3. **`sumTo k` for every target `k`.** A search-free theorem for every sufficiently large fuel, and coverage for any exhaustive run.

Everything stays on the existing Peano connection (`Cleap/Tests`' `N`, transported to `KicsLean.N.L`). Products, pairs and sort contexts are step R2.

Two tasks run in parallel:
- `doc/TASK-A1.md` edits the audit, `KicsLean/Unification.lean` and `KicsLean/Proofs.lean`;
- `doc/TASK-S1.md` adds `Cleap/Source/`.

So **add new files only**:
- `KicsLean/SortCounterexample.lean`;
- `KicsLean/OpenAnswer.lean`, for any runtime lemmas you need;
- `Cleap/Tests/OpenAnswer.lean` and `Cleap/Tests/SumTo.lean`;
- one import line each in the library roots (the test library's root is `CleapTests.lean`).

Don't add your modules to `Cleap/Tests/Audit.lean`, which pins the count of generated declarations and which A1 edits. Run the generated-code audit at the end of your own test files instead. Declare the queries under a namespace `Cleap.Tests.…`: in a check, `positive.R` was generated there but not in a plain namespace with `open Cleap.Tests`. If a bundle is missing elsewhere, report it. `#logic_evidence` takes the lift's name (`positive.L`).

Read the other modules, but don't edit them. If something you need is missing, define it in your own files and report it.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A negative result reported clearly, with the smallest failing case, is a success.

## Inputs

- **Design:** `doc/DESIGN.md`.
  - Sections: Meaning (especially "An answer denotes a relation"), Lifted types, and Evidence, assumptions and capabilities.
  - Requirements and decisions: L14, L17, L19, L22, D12, D23, D28, D32.
- **Earlier work:**
  - `doc/reports/REPORT-3i.md`;
  - `Cleap/Tests/Milestone.lean`, the pattern to follow;
  - `KicsLean/SearchSound.lean` (`Refining.search_answers`, `search_has_instance`, `search_exact`);
  - `KicsLean/SemLemmas.lean` (`add.L_sound`/`_complete`, `unify_sound`/`_complete`, `ensure.L_sound`/`_complete`).
- **Reviews:** `doc/REVIEW-24-36.md` §1, §2, §6; `doc/ARCHITECTURE.md` §5.
- **Lean:** 4.25.0, core only. `lake build --wfail`, `lake test`, `scripts/check-forbidden.sh`, `scripts/check-compat.sh` and `scripts/test-checks.sh` must keep passing.

## Rules

As in `doc/TASK-3i.md`:
- `decide +kernel` is allowed for closed computations over the real search.
- `native_decide` and new axioms are not.
- Theorems may use at most `propext`, `Quot.sound` and `Classical.choice`. Pin each headline theorem's axioms with `#guard_msgs` on `#print axioms`.
- Add no new *direct* use of a classical principle (`Classical.*`, `open Classical`, the `classical` tactic). L13's target is `propext` and `Quot.sound` only, and step A1 is shrinking the existing uses.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| K1 | What "covers" means | `Covers r v`: some reported `(a, D)` in `r.answers` and some coherent `σ` with `σ ⊨ D` and `sem σ a = value v`. That is one valuation for the whole answer (L17), never one per coordinate. `Refining.search_exact` states its coverage half with `Instance σ a.value v` and an existential threshold `n₀`; define `Covers` to match it, once, in `KicsLean/OpenAnswer.lean`. |
| K2 | Residual answers | An answer counts as residual when its value, resolved through its map, contains an undecided hole. State it as a decidable predicate, checked by `decide +kernel` on the concrete run. |
| K3 | Statements against the source | Source-level statements use the skeletons or plain functions, as T1 of step 3i does. They don't use `toRef` terms. `positive`'s relation is `∃ n, v = N.succ n`. |
| K4 | Search-free first | The coverage theorems derive from (a) a search-free success theorem for every sufficiently large fuel, and (b) `Refining.search_exact`'s threshold, taking the maximum of the two (REVIEW-24-36 §1). The concrete run's answers are not enumerated in the proof. T2-style concrete runs stay as separate operational regressions. |
| K5 | Explicit valuations | Every "for every solution" direction supplies its valuation explicitly (`Valuation.ofRoots` or a new constructor), with coherence proved, not found by `decide`. |

## Work and theorems

All without `sorry`. A theorem this brief lets you leave "stated" is a `def … : Prop`, used as an explicit hypothesis where later theorems need it.

### R1.0 The cross-sort counterexample (`KicsLean/SortCounterexample.lean`)

Take `i = prog [0]`, `j = prog [1]` and `D = [(i, alias j)]`.

| Id | Statement | Requirement |
| --- | --- | --- |
| X1 | `D.WellScoped`, by `wellScoped_sound`, and `[].addBind (i, .alias j) = some D` | Required |
| X2 | `N.L.probe D (hole i)` and `Pair.L.probe D (hole j)` both return `hole j` (or the current equivalent) | Required |
| X3 | No `GTerm` decodes both at `N.L` and at `Pair.L N.L N.L` | Required |

The module docstring says that this is the gap D28 closes, and that it is not a search bug: nothing shows that the search builds this map.

### R1.1 `positive` (`Cleap/Tests/OpenAnswer.lean`)

```lean
@[logic] def positive : N :=
  let x : N := free
  let y : N := free
  (x =:= N.succ y) &> x
```

| Id | Statement | Requirement |
| --- | --- | --- |
| P1 | A concrete run `positive.R.search 1` is exhaustive and reports exactly one answer, which is residual (K2). Check the per-round counts by `decide +kernel`. | Required |
| P2 | Search-free: for every `n`, with the valuation that sends `y`'s root to `n` and `x`'s root to `succ n`, `sem σ (positive.L m s₀) = value (succ n)` for every `m`: no fuel is needed, so say so. The valuation must be coherent, so that `x`'s argument hole is `n`; `Valuation.ofRoots` (`KicsLean/Equality.lean`) is the tool. | Required |
| P3 | Soundness: every instance of every reported answer of every run satisfies `∃ n, v = succ n`. | Required |
| P4 | Coverage: for every run that reports exhaustive, `Covers r v ↔ ∃ n, v = succ n`. Prove both directions for arbitrary `v`, from P2, P3 and K4. | Required |
| P5 | Non-vacuity: the reported answer of P1 has an instance. | Required |
| P6 | Denotation: `answers positive.R.run v ↔ ∃ n, v = succ n`, without search. | Required |

### R1.2 Negative control (`Cleap/Tests/OpenAnswer.lean`)

```lean
@[logic] def cyclic : N :=
  let x : N := free
  (x =:= N.succ x) &> x
```

| Id | Statement | Requirement |
| --- | --- | --- |
| C1 | A concrete run of `cyclic.R.search k` is exhaustive with no answers, by `decide +kernel`. Say in the report which path rejects it (the occurs check). | Required |
| C2 | Denotation: `¬ answers cyclic.R.run v` for every `v`. Finite ground terms have no solution of `x = succ x`. Cyclic rational trees are out of the specification. | Required |
| C3 | Absence, from C1 and the exhaustiveness theorem: no value at any fuel is covered. This is a theorem a user may cite. | Required |
| C4 | A starved run: `positive` and `cyclic` with a node budget too small to finish. `positive` needs 2 nodes, so budgets 0 and 1 starve it; find `cyclic`'s the same way. Each starved run reports `budgetCut = true` and `exhaustive = false`, and `Refining.search` does not stop early on it. | Required |
| C5 | Positive control for finite grounding (REVIEW-24-36 §4): a rigid (tier 2) identity on a free `Bool` exhausts at enough fuel and budget, under `searchAt`: a query with a tier 2 call gets no `R` (REPORT-3i C8). Contrast it with `c5f` in `Cleap/Tests/Combinations.lean`, a free Peano number, which never exhausts. | Required |

### R1.3 `sumTo k` for every target (`Cleap/Tests/SumTo.lean`)

```lean
@[logic] def sumTo (k : N) : N :=
  let x : N := free
  let y : N := free
  (add x y =:= k) &> x
```

| Id | Statement | Requirement |
| --- | --- | --- |
| G1 | Search-free success: for every `k`, `a` and `b` with `add a b = k`, the valuation that sends the two roots to `a` and `b` gives `sem σ (sumTo.L m s₀ (embed k)) = value a` for every `m ≥ m₀(a, b)`. Bound the guard's demand as well as the addition's. | Required |
| G2 | For every `k` and every exhaustive run of `sumTo k`, `Covers r v ↔ ∃ b, add v b = k`. | Required |
| G3 | Re-derive step 3i's T1 for `k = two` from G1 and the existing soundness direction (`answers_sound`), with no run, so that T1 no longer depends on the scheduler's counts. Keep the old proof as a regression. | Required |

A definition with parameters gets no `R` today (checked: `sumTo.L : Nat → Supply → N.L → N.L` is generated, `sumTo.R` is not). For each `k`, build the `Refining` program by hand as `fun n s => sumTo.L n s (embed k)`, with its refinement and goodness proofs, as `sumTwo_good` does. Report what the generator would need to emit it.

## Tests

As `#guard`s and pinned theorems in the new files.

| Test | Check | Expected |
| --- | --- | --- |
| O1 | The value of `positive`'s answer, resolved through its map | `succ (hole _)`, with the hole undecided |
| O2 | `positive` at fuel 0, 1 and 2 (`=:=` takes no fuel and `x` is never narrowed) | Exhaustive at every fuel, one residual answer; pinned |
| O3 | (Optional) A mutant: `(x =:= N.succ x) &> x` with the occurs check disabled in a local copy of the binding function (test module only, not shipped) | Reports an answer, so the control can tell the difference |
| O4 | `sumTo k` for `k = 0, 1, 3`, by `decide +kernel` | `{0}`, `{0, 1}`, `{0, 1, 2, 3}`, exhaustive |
| O5 | X1–X3 still hold | Pinned; R2 must change their status, not delete them |

## Acceptance criteria

- [ ] `lake build --wfail` succeeds; all checks pass.
- [ ] X1–X3, P1–P6, C1–C5 and G1–G2 are proved, with axioms pinned. G3 is done or explained.
- [ ] No new direct classical use.
- [ ] Only new files are added, plus import lines.
- [ ] `doc/TRACE.md` gains section 13 for R1, one row per theorem group, naming L14, L17 and L19.
- [ ] `doc/reports/REPORT-R1.md` is written.

## Out of scope

- Pairs, products and the joint answer `(x, y)` (step R2).
- A sort context or any change to `WellScoped` (R2). X1–X3 only record the gap.
- Changes to the audit (A1), source rules (S1), capability reporting (E1).
- Native numbers (D9) and literals.

## What to report back

Write `doc/reports/REPORT-R1.md` with:

1. **Status:** each acceptance criterion, and each theorem's status and pinned axioms.
2. **Design findings:** anything in `doc/DESIGN.md` or K1–K5 that proved wrong, unworkable or underspecified, with the evidence. This matters most. In particular, report whether exhaustiveness and residual answers interact as the design says, and how the fuel bounds `m₀` grow.
3. **Choices made** that this brief didn't fix.
4. **Proof cost:** size of each proof, and which lemmas a generator would have to emit to make P2 and G1 mechanical for a new query (input for step E1).
5. **Recommendations for step R2:** what the joint answer needs beyond what was built here.

Don't edit `doc/DESIGN.md`; put proposed changes in the report.
