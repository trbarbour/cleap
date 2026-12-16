# Report: step C3a (theory atoms inside the search: branch record, meaning, leaf reference)

16 December 2026 · brief: `doc/TASK-C3a.md` · design: `doc/DESIGN.md` D37, D12, D14, D23, D36 · code: `KicsLean/Core.lean` (payload), `KicsLean/AtomTheory.lean`, `KicsLean/Branch.lean`, `KicsLean/BranchSearch.lean` (new) · tests: `Cleap/Tests/Branch.lean` (new) · trace: `doc/TRACE.md` §30

All parts are done, C3a.0 to C3a.4, with one fallback the brief allows (K12, §3.4). The headline results:

> **Atoms live in the search without breaking `exists_model`.** A branch is the binding map and a path-local log of demanded atoms (D37). `Valid` has no satisfiability part, and no proof wanted one. The two-guard branch `x = 0`, `x = 1` is valid and no valuation holds for it (`b1_valid`, `b1_unsat`). Changing `Constraint.atom`'s payload from `Unit` to `LinAtom` needed no repair anywhere else: every existing statement and proof compiles unchanged.

> **The three properties are separate theorems** over valid branches: soundness of instances (S1 `searchB_sound`), coverage of candidates (S2 `searchB_covers`), presence of witnessed answers (S3 `searchB_witnessed`), and exhaustive rounds hold only witnessed answers (S4 `searchB_exhaustive`).

> **The branch search agrees with what came before.** Without atom guards it is `bfs`, answer for answer and flag for flag (A1 `searchB_noAtom`). For one guard at the root it covers exactly what step C1b's `bridgeX` covers, per valuation (A2 `searchB_root_iff`).

Every theorem depends on at most `propext` and `Quot.sound`, and the axioms are pinned.

## 1. Status

| Criterion | Status |
| --- | --- |
| Every check of `doc/CHECKS.md`; axioms pinned; the new test module is built by `lake test` | Met. The tests use no `@[logic]`, so the audit's pin is unchanged |
| C3a.0–C3a.1: V1–V3, T1, B1 (state), B3, B10 | Met |
| C3a.2–C3a.3: S1–S4, B1–B9 | Met |
| C3a.4: A1, A2, B11 | Met. B11 first by K12's fallback (§3.4), then fixed in a follow-up (§5) |
| TRACE §30; this report | Met |

| Id | Theorem | Axioms |
| --- | --- | --- |
| T1 | `LinAtom.truth_iff`, `truth_iff'` (truth is the column atom's truth through the checked table `colsOK`); `AtomLog.true_iff` (a log is true iff its columns read as naturals and the column atoms hold); `closed_no_truth` (a closed exact store leaves no valuation making the log true) | pQ |
| V1 | `Branch.Valid.post`, `Branch.Valid.extend`, `bchildren_valid`, `bbfs_valid` | pQ |
| V2 | `b1_valid`, `b1_unsat` (`Cleap/Tests/Branch.lean`); `exists_model` and the binding-only theorems unchanged | pQ |
| V3 | `N.L.post_idem` (same key, same payload: no change), `N.L.post_clash` (another payload: the clash outcome), `post_fresh`, `post_not_again` (a posted key is never posted again on that branch: the progress lemma) | pQ or none |
| S1 | `searchB_sound` | pQ |
| S2 | `searchB_covers` (no budget cut, nothing refused) | pQ |
| S3 | `searchB_witnessed` | pQ |
| S4 | `searchB_exhaustive` | pQ |
| A1 | `searchB_noAtom` | pQ |
| A2 | `searchB_root_iff` | pQ |

pQ = `[propext, Quot.sound]`. The definitions `LinAtom.truth`, `LinAtom.toAtom` and `N.L.bprobe` use no axioms.

| Test | Check | Result |
| --- | --- | --- |
| B1 | `x = 0` then `x = 1`, credit 0 | one unresolved candidate with both atoms logged; `undecided`; not exhaustive (`b1_view`, `b1_branch`) |
| B2 | the same, credit 5 | closed; exhaustive and empty (`b2_view`) |
| B3 | the same key twice | one payload: logged once (`b3_same`); two payloads: key refused, not exhaustive (`b3_other`) |
| B4 | `x =:= succ y`, then `x = 0` | closed on the exact store (`b4_closed`) |
| B5 | `x =:= y`, then `x = 0`, `y = 1` | closed (`b5_closed`) |
| B6 | tagged siblings | proved: both tagged pairs are solutions held by a reported candidate, and every reported solution is one of them, so the crossed pairs are rejected (`b6_exact`); exhaustive (`b6_exhaustive`) |
| B7 | guarded `failed`, credit 0 | exhaustive and empty (`b7_empty`) |
| B8 | guard in a deselected alternative; in a dropped argument | logs nothing, witnessed (`b8_alt`, `b8_arg`) |
| B9 | `x + x = 2` | one column, coefficient 2 (`b9_columns`); witnessed with `x = 1` (`b9_view`) |
| B10 | pair-sorted ID; field of a root decided to zero | refused before evaluation (`b10_pair`, `b10_dead`) |
| B11 | the binding-only search on B1's term | after §5: no answer, `narrowingCut`, not exhaustive (`b11`); B7's term not exhaustive (`b11_b7`); B8's still exhaustive (`b11_b8`); a generated type cuts (`b11_generated`); the branch search is not exhaustive (`b11_branch`) |

## 2. What was built

- **Payload (K1).** `LinAtom` in `Core.lean`: terms `(ID × Int)`, a constant, `le` or `eq`. Its derived instances use no axioms, as R8 requires of Core.
- **One theory module (K2, K3).** `KicsLean/AtomTheory.lean` holds everything that cases on the payload: truth under a valuation (`truth`: every referenced ID must decode as a number, else false), the column table (`AtomLog.cols`, duplicate-free; `linOf` adds repeated occurrences), the translation `toAtom` to step C1's `Linear.Atom`, the reference check `refsOK` (live and number-sorted), and the laws.
- **Branch (K4–K6).** `Branch` = map and log. `Valid` = well-scoped, compatible, every reference live and number-sorted, keys without duplicates. `Holds` = coherent, sorted, satisfies the map, every logged atom true.
- **Probe (K7).** `BProbe` adds `post g a` and `clash g a` to the binding-only outcomes. The probes of `N.L` and `Bool.L` post an atom guard only when they reach it; a guard already logged with the same payload is passed. The class `BranchTerm` states what the search needs of a probe: agreement with the binding-only probe of the erased term (`bprobe_cases`), with `realize σ` (atoms replaced by their truth under `σ`) and the joint meaning `semA` (`semA_realize`).
- **Search (K8–K11).** `bbfs` is `bfs` over branches. `searchB` runs one round, then labels each value leaf: an empty log is `witnessed []` without a solver call; otherwise the exact store is rebuilt from the leaf's map and columns and `solve` is run; all leaves closed drops the answer, a checked model labels it witnessed, anything else unresolved. `undecided` is computed from the surviving candidates. A clash or a failed reference check records the key in `refused`; an exhaustive round needs `refused = []`.

## 3. Design findings against D37 and K1–K12

### 3.1 No proof wanted satisfiability inside `Valid`

None of V1, S1–S4, A1 or A2 needed it. S1 and S2 take `Holds` as a hypothesis for the valuation they talk about; S3 builds its own valuation. This confirms D37's separation: validity is what the search maintains, satisfiability is what the leaf check decides.

### 3.2 The shorter route for the witness worked

S3 follows `doc/REVIEW-55-61.md` "A shorter route": the witness valuation is the sorted model `smodel` of the leaf's map after pinning every column to the solver's checked model (`numBinds_ok`, `pins_ok`). No re-probe and no `hasValue` call are needed, so step C1b's open X3b obligation does not arise here.

### 3.3 Two meanings, for now

The binding-only `sem` and `Constraint.holds` keep today's reading of an atom guard (it fails). The branch search is judged against a separate joint meaning, `semA`, that reads atoms by `LinAtom.truth`. This kept every existing statement unchanged, as the brief asks. **Proposal for C3d:** once the binding-only entry points no longer need the stub's reading, make `sem` read atoms by `truth` and drop `semA` (`semA_realize` then becomes the identity on atom-free terms). Until then a reader of `sem` sees atom guards fail.

### 3.4 K12: the fallback (fixed since, §5)

The binding-only probe sends an atom guard through `checkConstraint`, which answers `.bad`; the branch fails; the round reports an exhaustive empty result (`b11_pinned`). K12 asks for undecided or the invalid outcome. That is not a local change: `checkConstraint` has three outcomes that the generator matches on (`Cleap/Meta/Connect.lean`), and the agreement and completeness proofs case on them. Per the brief, today's behaviour is pinned and **the surface slice C3d is blocked on it**. A candidate fix for C3d: let an atom guard probe and mean `cut` in the binding-only layer (`sem` gives `.cut`, the probe gives `.cut`). A cut sets `narrowingCut`, so the round is not exhaustive, and probe and `sem` keep agreeing. Its cost is the guard cases of the agreement and completeness proofs.

### 3.5 Choices the brief did not fix

- **The log is an association list**, newest first, looked up by key. `Valid.keys` (no duplicate keys) makes it a finite map in K4's sense; a list keeps the path order, which the columns use.
- **Refused keys** are a list in the result, not a flag. A clash (K7) or a reference that is dead or not a number (K5) drops that child and records its key. It is not a failure of the branch: `exhaustive` is false while anything is refused.
- **An empty log is witnessed without the solver.** This gives A1 exactly, with no hypothesis on the solver.
- **`Bool.L` atoms.** The payload's operands are number-sorted IDs. A `Bool.L` term can carry an atom guard over number IDs, and `Bool.L` has a `BranchTerm` instance; the tests use `N.L` only.
- **B8, unused argument.** Hand-built terms are first order, so an argument a function never inspects is dropped by Lean before the search sees it (`b8_arg`). The substantive case is the deselected alternative (`b8_alt`).
- **Tests compare projections.** `N.L` has no decidable equality (choices hold functions), so tests compare values as numbers, logs, maps and labels.

### 3.6 Cost of rebuilding the store at each leaf

Every value leaf with a non-empty log builds the exact store from its whole map (chains up to the map's length) and calls the solver with the leaf's credit. Nothing is shared between leaves or along a path. The work per round is the number of value leaves times (map size × chain length + solver credit). Rounds here are small; no timing was taken. Since logs are path-local and maps only grow along a path, C3b could cache the store per branch and extend it at each step.

## 4. What C3b needs

- **Where a refutation plugs in.** In `bchildren`'s `post` case, after `refsOK`: build the exact store of the map with the extended log, run the solver, and drop the child when every leaf is closed. `closed_no_truth` is already the coverage obligation: a closed store leaves no valuation that makes the log true, so S2's induction goes through with one more case. The same check can run after an `assume` or `need` step when the log is non-empty, since a binding can close a store.
- **Threading credit.** K4 keeps credit out of `Branch`. Carry it beside the branch in the frontier, `(Branch × Nat)`, split it at `branchMaps` forks (step C4's even split, remainder first), spend it at guard checks, and give the rest to the leaf. The account to prove is step C1b's `solve_leaves_le` summed over a round: total solver work at most the round's credit.
- **A theorem to keep.** S4 and A1 should survive unchanged: a refutation only removes candidates that S2 no longer needs.

## 5. Follow-up: K12 fixed

Advised by Fable (no escalation). The binding-only layer now reads an atom guard as undecided:

- `Check` gains a fourth outcome, `atom`; `checkConstraint D (.atom _) = .atom`; every probe maps it to `.cut` (`KicsLean/Search.lean`, the branch probes, and the generator's probe, `Cleap/Meta/Connect.lean`, one match alternative). The constructor makes Lean's exhaustiveness check find every consumer (`Check.Alike` gained a case).
- Every `sem` (and `gsem`) guard case is `c.gate σ (sem σ x)`, with `Constraint.gate` in `Meaning.lean`: bindings pass or fail as before; an atom cuts. `Constraint.holds` is unchanged.
- One class field changed: `SemTarget.sem_guard` now states the `gate` form. It is an internal proof interface that mirrors `Meaning.lean`; Fable judged the change consequential, not a weakening. No headline statement gained a hypothesis or lost a conclusion: `Agrees`, `Completes`, `SortedTerm`, `BranchTerm`, S1–S4, A1, A2 are verbatim. The repaired proofs only gained the atom case of guards, which is vacuous wherever a value is claimed.
- **New theorem** `N.L.sem_semA`, `Bool.L.sem_semA`: where `sem` is not a cut, `semA` equals it. The binding-only meaning approximates the joint one. Under the old reading this was false (`sem` said `fail` where an atom could be true). No axioms.
- Cost: a guarded `failed` (B7) is no longer exhaustive under the binding-only search; the branch search decides it.

**Proposals (not DESIGN.md edits).**
- D12: a narrowing cut also arises when a binding-only search meets an atom guard.
- §3.3 is revised: once K12 holds, merging `semA` into `sem` conflicts with `Completes.simulate` (the probe cuts where `sem` would give a value). Either `sem` stays the binding-only approximation, bridged by `sem_semA`, or `Completes` is restated. This is for the design review before the C3d brief.
