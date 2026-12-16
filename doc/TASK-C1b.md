# Task brief: step C1b (witnesses, exact stores and one work account)

16 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-39-53.md` §2, §4 and §5, `doc/reports/REPORT-C1.md` finding 3 (K12), and `doc/DESIGN.md` D36, D14, D23, L14, L17

## Goal and scope

Step C1's bridge labels an answer `confirmed m` when `m` is a model of the store derived from the answer. That store is a relaxation: it holds the atoms, `x ≥ 0` per variable, and `x = n` only where the map fixes a whole numeral. So a "confirmed" answer may have no instance. Checked by running `main` at `56a8b6c`:

```lean
def xEq0 : Atom := .eq ⟨[1], 0⟩                    -- x = 0
def r := Cleap.Tests.OpenAnswer.positive.R.search 1  -- one answer, x = succ y
#eval (bridge boxSolver 1 [xId, yId] [xEq0] r).answers.map (·.label)
-- [confirmed [0, 0]]
#eval (bridge boxSolver 1 [xId, yId] [xEq0] r).flags.undecided
-- false
```

No valuation satisfies both `x = succ y` and `x = 0`. The theorems of step C1 survive, because refuting a relaxation is sound and coverage asks for a joint valuation. But the label must not be read as presence, and nothing may be built on it until it can't be (D36). Parts, in stop order:

- **C1b.0** Pin the two counterexamples as regressions.
- **C1b.1** Labels that say what was checked, and a checked joint witness.
- **C1b.2** The exact store for the Peano part of a map, with both directions proved.
- **C1b.3** One work account across the children of a split.
- **C1b.4** A constrained result carries its context; atom indices are validated.
- **C1b.5** (Optional) A run of no stages can't report exhaustive.

Two tasks run in parallel:
- `doc/TASK-E2.md` works on PR 47's branch (`Cleap/Meta/Lift.lean`, `KicsLean/Rigid*.lean`, `KicsLean/Grounding.lean`);
- `doc/TASK-S3.md` edits `Cleap/Source/`, `Cleap/Bridge/` and `Cleap/Meta/Capability.lean`.

You may edit `KicsLean/Constrained.lean`, `KicsLean/Solver.lean`, `KicsLean/Linear.lean`, `KicsLean/Fair*.lean` (C1b.5 only), their tests under `Cleap/Tests/`, and add new modules. In `KicsLean.lean`, leave the last import line alone: PR 47 adds one there.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** C1b.0 and C1b.1 together are a complete, safe change.

## Inputs

- **Design:** `doc/DESIGN.md`: Evidence ("Evidence keeps its meaning between layers"), D12, D14, D23, D28, D36.
- **Review:** `doc/REVIEW-39-53.md` §2, §4 (last paragraph), §5 (first paragraph).
- **Code:** `KicsLean/Constrained.lean` (`numeral`, `storeOf`, `classify`, `bridge`, `CoversC`, `confirmed_models`, `bridge_complete`, `bridge_exhaustive`), `KicsLean/Solver.lean` (`solve`, `solve_models_iff`), `KicsLean/SortedModel.lean` (`smodel`), `KicsLean/Sorts.lean` (`Compatible`), `KicsLean/Equality.lean` (`Valuation.ofRoots`).
- **Lean:** 4.25.0, core only. Every check of `doc/CHECKS.md` must pass. Axioms at most `propext` and `Quot.sound`, pinned. Watch `omega` on `↔` goals and `simp` on `if` conditions: both pulled in `Classical.choice` in step C1.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| W1 | Labels | `storeModel m`: `m` models the derived store. `witnessed w`: `w` is data from which one valuation is built and checked. `unresolved`. The name `confirmed` goes. |
| W2 | What a witness is | From a model `m`, build a valuation that gives each listed variable its number (`Valuation.ofRoots` or a successor of it), extended to the IDs the map mentions. Check, by a Boolean function proved sound, that it is coherent on those IDs, satisfies every entry of the map, and gives the answer's value an instance. The atoms hold by `checkModel`. `witnessed_sound`: a witnessed answer has an instance that satisfies the atoms, which is `CoversC` for that answer. |
| W3 | A model that doesn't lift | The answer stays, labelled `storeModel` or `unresolved`. It is never dropped: another model might lift. |
| W4 | `undecided` | Set when some kept answer is not `witnessed`. So an exhaustive constrained result has only witnessed answers, and each of them is present. Restate `bridge_exhaustive` accordingly. `bridge_complete` and `coversC_bridge_iff` keep their statements. |
| W5 | The exact store | Intern the canonical IDs reachable from the listed variables through the map. Give each a column. Emit an equality for an alias, `u = 0` for a zero decision, `u = v + 1` for a successor with child `v`, and `u ≥ 0` for every column. Listed variables keep columns `0 … n − 1`; the other columns are private and existentially quantified. Sharing is preserved: one column per canonical ID. |
| W6 | Its law | For a well-scoped map compatible with a context that gives every interned ID the sort of numbers: some extension of `ρ` to the private columns models the exact store and the atoms, iff some coherent valuation satisfies the map, gives the listed variables the values `ρ`, and so satisfies the atoms. Both directions. The reverse direction builds **one** valuation; a default sorted model is not enough, since it need not take the solver's numbers. |
| W7 | Outside the Peano part | If an interned ID has another sort, or the context doesn't say, the exact store is not built: the answer is classified from the relaxed store and can be at most `storeModel`. |
| W8 | Work account | `solve` threads one budget through both children of a split and returns what is left. `solve_models_iff` keeps its statement. New: the number of solver calls is at most the budget, and so is the number of leaves minus one. |
| W9 | Context | `CResult` carries the variable list and the atoms it was built from, as fields or as indices. An atom that mentions a column outside the listed variables makes `bridge` refuse the query (an explicit error value), not misread it. |
| W10 | No stage run | A search over an empty list of stages must not report exhaustive. Keep `Refining.search`'s pinned results unchanged: make the empty case unrepresentable in the public functions, or return an explicit status. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| R0 | The regression: `positive` with `x = 0` is never `witnessed`, and its result is undecided or the answer is dropped by a checked closure | Required |
| R1 | `witnessed_sound` (W2) | Required |
| R2 | `bridge_exhaustive'`: an exhaustive constrained result's answers are all witnessed, and each has an instance satisfying the atoms | Required |
| R3 | `coversC_bridge_iff` and `Refining.bridge_complete` still hold | Required |
| X1 | `exactStore_sound`: a valuation as in W6 gives a model of the exact store | Required for C1b.2 |
| X2 | `exactStore_complete`: a model of the exact store gives a valuation as in W6 | Required for C1b.2 |
| X3 | With the exact store, a checked model always lifts: `storeModel` on an exact store implies a witness exists, and the bridge produces it | Required for C1b.2 |
| X4 | The exact store refutes the regression: `x = 0`, `x = y + 1`, `y ≥ 0` has a checked closing certificate | Required for C1b.2 |
| B1 | `solve_models_iff` under W8; `solve_calls_le`, `solve_leaves_le` | Required for C1b.3 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| T1 | `positive` with `x = 0`, relaxed store | not witnessed; `undecided` set |
| T2 | An alias: `x =:= y`, with atoms `x = 0` and `y = 1` | as T1 on the relaxed store; closed on the exact store |
| T3 | `positive` with `x = 0`, exact store, a solver that can combine three atoms | closed, answer dropped, exhaustive and empty |
| T4 | `positive` with `x = 2` | On the exact store: witnessed, with the valuation `x = 2`, `y = 1`; exhaustive. On the relaxed store the box solver's first model, `[2, 0]`, doesn't lift, and the answer stays `storeModel` (W3) |
| T5 | `positive` with `x ≥ 1` | witnessed for one model that lifts (on the exact store, every model does), and the residual store is kept: finding a witness is not describing every solution |
| T6 | Step C1's T10 and T11 | same coverage; labels now `witnessed` |
| T7 | A variable of pair sort among the interned IDs | exact store not built; at most `storeModel` |
| T8 | A solver that splits on a redundant atom forever, fuel 10 | at most 10 calls and 11 leaves; a test-only copy of the old driver gives 2^10 leaves at the same fuel |
| T9 | An atom over column 5 with two listed variables | refused |
| T10 | (C1b.5) the empty stage list | not exhaustive, or not expressible |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned.
- [ ] C1b.0 and C1b.1: R0–R3, T1, T2, T6, and the relaxed-store halves of T4 and T5.
- [ ] C1b.2: X1–X4, T3, T7, or a report of exactly what is proved and what blocks the rest.
- [ ] C1b.3: B1, T8. C1b.4: T9.
- [ ] `doc/TRACE.md` gains section 23. `doc/reports/REPORT-C1b.md` is written.

## Out of scope

- Capsules, counts and any collection interface (they wait for Q22 and for this step).
- Atoms inside the search node (`Constraint.atom`), which needs its own design debate.
- New theories: divisibility certificates, rationals, disequalities.
- Sums and generated products.

## What to report back

Write `doc/reports/REPORT-C1b.md` with: the status of each criterion and theorem, with pinned axioms; **design findings** against D36 and W1–W10, with evidence (this matters most), in particular whether the exact store's law needed more than well-scopedness and sort compatibility; choices this brief didn't fix; the cost of the exact store (columns and atoms per map entry); and what atoms inside the search node would need from it. Don't edit `doc/DESIGN.md`; put proposed changes in the report.
