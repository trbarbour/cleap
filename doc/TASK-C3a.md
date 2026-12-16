# Task brief: step C3a (theory atoms inside the search: branch record, meaning, leaf reference)

16 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-55-61.md` ("Decision on REVIEW-C3", "A minimal branch and its invariants", slices C3.0 and C3.1), `doc/REVIEW-C3.md`, and `doc/DESIGN.md` D37, D12, D13, D14, D23, D36, L23

## Goal and scope

Today a theory atom attaches to a query, outside the search, and `Constraint.atom (a : Unit)` is a stub. This step puts atoms into the search, in the form D37 fixes: a **branch record** with the binding map and a separate, path-local log of demanded atoms. Validity and satisfiability stay separate. The reason is a theorem already in the repository. Every well-scoped map has a model (`exists_model`), but two guards asserting `x = 0` and `x = 1` are well-scoped, well-sorted, and must be kept when the solver has no allowance. So atoms can't be entries of the map without making that theorem false.

This is the first of four slices (C3a–C3d in `doc/DESIGN.md`'s plan). It builds the state, its meaning, and a **reference search that checks at the leaf only**. Pruning at guards, replay across rounds, parallel rounds and the user's surface are later slices. Parts, in stop order:

- **C3a.0** The payload and its one theory module.
- **C3a.1** The branch record, validity and the joint meaning.
- **C3a.2** Posting demanded guards, and the reference search over branches.
- **C3a.3** The leaf check, per-answer logs, flags, and the three theorems.
- **C3a.4** Agreement with the binding-only search and with step C1b's bridge.

Two tasks run in parallel:
- `doc/TASK-S3.md` edits `Cleap/Source/`, `Cleap/Bridge/`, `Cleap/Meta/Capability.lean`;
- `doc/TASK-C2c.md` edits `KicsLean/Capsule*.lean` and adds a module under `Cleap/Meta/`.

You may change `Constraint.atom`'s payload in `KicsLean/Core.lean` and repair what that breaks, and add new modules under `KicsLean/` and tests under `Cleap/Tests/`. Keep every existing theorem's statement about the binding-only search. Hand-built guards are enough: don't change the generator.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A negative result with the smallest failing case is a success.

## Inputs

- **Design:** `doc/DESIGN.md` D37 (and its rejected alternatives), D12, D14, D23, D36; Evidence ("Evidence keeps its meaning between layers").
- **Review:** `doc/REVIEW-55-61.md`, the whole first half.
- **Code:** `KicsLean/Core.lean` (`Constraint`, `guard`), `KicsLean/Search.lean` (`probe`, `checkConstraint`, the `assume` child, `searchAt`), `KicsLean/Meaning.lean` (`Constraint.holds`, `Coherent`, scope rules), `KicsLean/Unification.lean` (`exists_model`), `KicsLean/Sorts.lean`, `KicsLean/SortedModel.lean` (`smodel_spec`), `KicsLean/Linear.lean`, `KicsLean/Solver.lean` (`solveW`), `KicsLean/ExactStore.lean` (`exactStore_law`, `witnessedX_sound`, `labelExact`), `KicsLean/Constrained.lean` (`bridgeX`, `CoversC`).
- **Lean:** 4.25.0, core only. Every check of `doc/CHECKS.md` must pass. Axioms at most `propext` and `Quot.sound`, pinned.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| K1 | Payload | A linear integer atom over IDs: a list of (ID, coefficient) pairs, a constant, and `≤ 0` or `= 0`. An ID may occur more than once; occurrences add. It stays in `Type`. It must be definable where `Core.lean` can use it. |
| K2 | One theory module | Everything that cases on the payload's theory lives in one module: truth under a valuation, renaming to solver columns, and the check. Elsewhere the payload is opaque behind those laws, so a second theory later changes that module only (Q23). |
| K3 | Truth of an atom | Directly under a valuation: each referenced ID must decode as a natural number, and the linear expression must evaluate as the relation says. If a referenced ID doesn't decode, the atom is false. Coherence alone doesn't give decoding, so state the obligation. The exact store implements this meaning; it doesn't define it. |
| K4 | Branch | `Branch`: the binding map, and `asserted`, a finite map from guard keys to atoms. A guard key is the guard's ID in its own type. Solver allowance, caches and scheduling are not part of a branch. |
| K5 | Validity | `Valid Γ b`: the bindings are well-scoped and compatible with `Γ`; every atom refers to IDs that are live under the current bindings and have the number sort; no key has two payloads. A child whose parent is decided to a constructor without that field is not live. |
| K6 | Meaning | `Holds Γ σ b`: `σ` is coherent and sorted for `Γ`, satisfies the bindings in the existing sense, and makes every atom in `asserted` true (K3). The existing meaning of map satisfaction is unchanged. |
| K7 | Posting | Only a **demanded** guard posts: the probe, on reaching an atom guard whose key is not in the log, asks the search to post it and re-probes under the extended branch, as the existing `assume` child does for bindings. Same key and same payload: no change. Same key, different payload: an explicit invalid-translation outcome, never a silent skip and never a failure of the branch. A progress lemma shows a replay can't post one guard forever. An atom guard in an unused argument or an unselected alternative asserts nothing. |
| K8 | Leaf check | At a value leaf, build the store afresh from the bindings and every live reference (step C1b's exact store), map IDs to dense columns through a checked table (private columns hidden; two occurrences of `x` add into one column), and run `solveW`. Label the candidate as D36 says: closed and dropped, *witnessed* with one valuation checked against bindings, atoms and value together, or *unresolved*. |
| K9 | Answers | Each answer carries its own log. No atom list per result. |
| K10 | Flags | `undecided` is computed from the candidates that survive unresolved. Nothing sticky is set at a guard. Budget and narrowing cuts keep their meaning. |
| K11 | Rounds | One self-contained round (`searchAtB` or similar). No accumulation across rounds and no deduplication (D23). |
| K12 | The old search | The binding-only entry points and their theorems stay. On a term that demands an atom guard, the binding-only search must not report an exhaustive result: it reports undecided, or the invalid outcome. Today the stub makes such a branch fail, which would read as absence. If this needs more than a local change, pin today's behaviour in a test, report it, and note that the surface slice is blocked on it. |

## Theorems

Without `sorry`. State each over valid branches; none may assume satisfiability.

| Id | Statement | Requirement |
| --- | --- | --- |
| V1 | Posting and binding steps preserve `Valid` | Required |
| V2 | A valid branch need not hold: the two-guard example is valid and no valuation holds for it. `exists_model` and the binding-only instance theorem still compile unchanged | Required |
| V3 | Idempotence and the progress lemma of K7; the incompatible reuse is detected | Required |
| T1 | The theory module's laws: truth is invariant under renaming to columns through a checked table; the check is sound for truth | Required |
| S1 | **Soundness of instances:** for a reported answer with branch `b`, every valuation with `Holds Γ σ b` that gives the value an instance gives an answer of the program in which every demanded atom is true | Required |
| S2 | **Coverage of candidates:** if the round reports no cut, every valuation under which the program has a value and its demanded atoms are true is covered by a reported candidate, witnessed or unresolved | Required |
| S3 | **Presence:** a witnessed answer has an instance under one valuation that holds for its branch | Required |
| S4 | An exhaustive round (no cut, nothing undecided) has only witnessed answers; with S2 this is exactness | Required |
| A1 | On a program with no atom guards, the branch search and `searchAt` give the same answers and flags at equal budgets | Required |
| A2 | For one unconditional guard at the root, the branch search covers exactly what `bridgeX` covers for the same atom | Required, per valuation |

## Tests

Hand-built terms over `N.L` and `Bool.L`, in a new test module.

| Test | Check | Expected |
| --- | --- | --- |
| B1 | Two guards on one path, `x = 0` then `x = 1`, solver credit 0 | a valid branch, one unresolved candidate, `undecided` set, no presence claim |
| B2 | The same with enough credit | closed by a checked certificate; exhaustive and empty |
| B3 | The same key posted twice with one payload; then with another payload | no change; the invalid outcome |
| B4 | Step C1b's successor example as a demanded guard: `x =:= succ y`, then the atom `x = 0` | closed |
| B5 | Step C1b's alias example as demanded guards | closed |
| B6 | **The tagged siblings.** A choice of two results over the same free `x`: the left requires `x = 0` and returns the first tag, the right requires `x = 1` and returns the second | Exactly the two tagged assignments are solutions; the two crossed assignments are rejected. Prove it, don't only list the returned tags |
| B7 | A guarded `failed`, credit 0 | exhaustive and empty: an inconclusive guard followed by failure leaves nothing unresolved |
| B8 | An atom guard inside an argument that is never inspected, and inside an unselected alternative | asserts nothing |
| B9 | An atom with `x` twice | one column, coefficient 2 |
| B10 | An atom over a pair-sorted ID, and over a field of a root decided to zero | not valid; refused before evaluation |
| B11 | K12: the binding-only search on B1's term | not exhaustive |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit covers the new test module.
- [ ] C3a.0–C3a.1: V1–V3, T1, B1 (state only), B3, B10.
- [ ] C3a.2–C3a.3: S1–S4, B1–B9.
- [ ] C3a.4: A1, A2, B11 (or K12's fallback, reported).
- [ ] `doc/TRACE.md` gains section 29. `doc/reports/REPORT-C3a.md` is written.

## Out of scope

- Any solver call before the leaf; threading solver credit across guards and forks (C3b).
- Rounds, accumulation, replay, parallel rounds (C3c).
- The `atom!` surface, generator changes, and a source rule for atoms (C3d).
- A second theory or an open registry (Q23). Capsules over constrained computations.
- Sorts other than the Peano numbers as atom operands.

## What to report back

Write `doc/reports/REPORT-C3a.md` with: the status of each criterion and theorem, with pinned axioms; **design findings** against D37 and K1–K12, with evidence (this matters most), in particular whether any proof wanted satisfiability inside `Valid`, and whether X3b's shorter route (`doc/REVIEW-55-61.md`, "A shorter route") worked for the leaf's witness; choices this brief didn't fix; the cost of rebuilding the store at each leaf; and what C3b needs: where a certified refutation at a guard would plug in, and how the credit should be threaded. Don't edit `doc/DESIGN.md`; put proposed changes in the report.
