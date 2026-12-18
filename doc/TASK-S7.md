# Task brief: step S7 (the switch: the search reads references through representatives)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-B4-V4.md` (S6), `doc/reports/REPORT-S6.md` (F1 to F8, proposals 1 to 4), and `doc/DESIGN.md` D36, D37, D41, L14, L17, L19, Q27

## Goal and scope

Step S6 prototyped, beside the present definitions, a branch and an exact store that read references through canonical representatives (`KicsLean/AliasBranch.lean`): admission by reachability (`refsOKA`), validity (`ValidA`), the store of the canonized log (`exactStoreA`) and the leaf check on it (`leafLabelA`), with agreement on alias-free maps. This step makes them the search's own.

Astra found a change of public interface hidden in that. Read on `main` at `f5a2459`: `exactStoreA_complete` reads a model against the **canonical** columns, `(b.log.canonize b.map).cols`. `Certified` (`Cleap/Bridge/Statement.lean`) names the **raw** ones: `ModelCert σ c.answer.branch.log.cols m`. If two raw fields collapse into one canonical column, a model with one entry can't be read by position as two.

## What was checked before this brief

On Lean 4.25.0 at `f5a2459`, with `KicsLean/AliasMatrix.lean`'s map for case M1 (`x` opened, `y` aliased to `x`) and a log with one post on `x.0` and one on `y.0`:

```lean
def lg : AtomLog := [(g1, at2 x0), (g2, at2 y0)]
theorem z1 : lg.cols.length = 2 ∧ (lg.canonize D_M1).cols.length = 1 := by decide   -- no axioms
```

Both posts are admitted through representatives (`refsOKA` is true for each), and the present check refuses the one on `y.0`. So the mismatch is reachable by an admitted log, and a canonical model of length one meets a raw column list of length two.

Parts, in stop order:

- **S7.0** Pin the column mismatch and today's runs.
- **S7.1** The column map, and the expansion of a model.
- **S7.2** The switch, in one change.
- **S7.3** A legality rule for a bind guard; `t6` without its check at fuel 0.
- **S7.4** The witness stream, tested through the actual search.

Four tasks run beside this one: `doc/TASK-V5.md` and `doc/TASK-V6.md` (the pairing generator), `doc/TASK-B5.md` (which states a run theorem in a new module on top of the present lemmas; whichever of the two merges second merges `main` and keeps the other's theorems), `doc/TASK-P5.md` (products; it adds modules and doesn't edit the branch search).

You may edit the branch, search, store and derivation modules under `KicsLean/` (`Branch.lean`, `BranchSearch.lean`, `BranchPrune.lean`, `ExactStore.lean`, `Legal.lean`, `Derive.lean`, `AliasBranch.lean` and those that depend on them), `Cleap/Meta/Legal.lean` (the bind-guard rule), `Cleap/Bridge/T6Run.lean`, and tests. **Don't change `Certified`, `ModelCert` or any statement of `Cleap/Bridge/Statement.lean`.** Don't edit the pairing generator or `Cleap/Meta/Capability.lean`.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** S7.2 is one change: don't merge a state in which admission and labels disagree.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| X1 | The public model | Stays a vector over the raw log's columns, so `Certified` keeps its statement and no client changes. The search expands the canonical model through a column map from each raw column to its canonical one, and the expansion is proved to satisfy `ModelCert` at the raw columns. Carrying the map with the witness is the alternative; it changes the public statement, and is taken only if expansion can't be proved. Report which. |
| X2 | One change | Admission (`bchildren`), refusal (`refusedP`, `refusalOf`: a dead field when a reference isn't reachable), validity (`Branch.Valid.refs` through `Reach`), labels (`leafLabel` on the canonized log) and certification switch together. |
| X3 | The log | Raw. A representative is checked at admission and applied when the store is built, and is never written (REPORT-S6 F4). Key consistency compares raw payloads. |
| X4 | The value law | For reachable IDs only (REPORT-S6 F2). Every ID an admitted atom mentions is reachable. |
| X5 | The earlier results | Stay, as the special case: on an alias-free map the new definitions equal the old (`validA_iff_valid` and its companions), so the theorems of steps S4 and S5 are re-proved from the new ones or kept through agreement. The derivation drops its alias-free premise for admission, since reachability is monotone under every extension of the map. |
| X6 | The bind guard | Legality gets a rule for a guard on a unification: a reference reachable before the assumption stays reachable after it. The generated walk emits it. `t6.legal` is then generated at every fuel, and the root check evaluated at fuel 0 goes. |
| X7 | Unopened fields | An unopened successor's field stays refused. A field of an unopened parent whose type has one constructor needs a live typed parent and a proved field step through the store; a constructor at a descendant type doesn't make an unreachable ancestor live. That case is out of scope here, and is the joint step with products. |
| X8 | Not in the solver | No substitution inside the solver stands in for any of this. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| Z1 | The mismatch: for the branch of case M1 with both `x.0` and `y.0` posted, the canonized log has one column where the raw log has two | Required, pinned |
| Z2 | The column map is total on the raw columns of a valid branch, and the expanded model satisfies `ModelCert` at the raw columns under the valuation `exactStoreA_complete` gives | Required for S7.1 |
| Z3 | Soundness of the switched search (as `branch_sound`), and its refusal case with fewer refusals | Required for S7.2 |
| Z4 | Witnessed labels through the canonized store (as `branch_witnessed`), which S6 left open | Required for S7.2 |
| Z5 | `searchIStages_cert` and `Certified.of_good_typed`, with their statements unchanged | Required for S7.2 |
| Z6 | The run theorems (`run_witnessed_any`, `run_stream_stop_any`) and the derivation from success, with the alias-free premise dropped for admission | Required for S7.2 |
| Z7 | The bind-guard rule is sound; `t6.legal` at every fuel, generated; `t6`'s theorems of step S4 without `t6_rootOK` | Required for S7.3 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| I1 | M1 to M7 of step S6, run through the present search and witness stream, before the switch | Pinned as they are today |
| I2 | The same after the switch | M1, M2: admitted, with a witness whose raw vector repeats the shared value. M5: refused as a dead field. M6: one log entry, no clash. M3, M4: the same represented assignments on the public roots |
| I3 | A witness whose canonical columns are in another order than the raw ones | The raw vector is in the raw order |
| I4 | A repeated raw column | One canonical column; both raw entries equal |
| I5 | Every `#logic_record` pinned in the tree | Unchanged, or each change listed in the report |
| I6 | The benchmarks of REPORT-C3b and K7 | No witnessed label lost; refusals that disappear are listed |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] S7.0: Z1, I1. S7.1: Z2. S7.2: Z3 to Z6, I2, I5, I6.
- [ ] S7.3: Z7. S7.4: I3, I4.
- [ ] No statement of `Cleap/Bridge/Statement.lean` changed.
- [ ] `doc/TRACE.md` gains section 71. `doc/reports/REPORT-S7.md` is added.

## Out of scope

- Fields of a pair, and admission by type (X7).
- Unification in the generated pairing (`#logic_pairing` still refuses `t6`).
- Scope and type clauses for atoms inside goodness and typing (D39).
- Sums (Q21).

## What to report back

In `doc/reports/REPORT-S7.md`: the status of each criterion and theorem; **design findings** against D36, D37, Q27 and X1–X8, with evidence (this matters most). In particular: whether expansion sufficed or the map had to travel with the witness; what in the proofs of steps S4 and S5 depended on alias-freedom beyond admission; what the switch cost in refusals and in witnessed labels; and what a field of a pair still needs. Don't edit `doc/DESIGN.md`; propose changes in the report.
