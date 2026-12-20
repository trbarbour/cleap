# Report: step A4 (roots, absence, support two)

20 December 2026 · brief: `doc/TASK-A4.md` · design: `doc/NEGATION.md`, `doc/DESIGN.md` D43, `doc/reports/REPORT-A3.md`, `doc/reports/REPORT-R3.md` · code: `Cleap/Bridge/NegTable.lean` (root searches, absence searches), `Cleap/Bridge/AbsCases.lean` (the extended library's search by root, the support-two theorem, the inventory), `Cleap/Bridge/ValRule.lean` (`libXV`), `Cleap/Bridge/NegTableGen.lean` (the command on `libXV`, `hints`) · tests: `Cleap/Bridge/A4Tests.lean` (new) · trace: `doc/trace/A4.md`

**Status: complete, A4.1 to A4.6.** The audit's budget needed the check 2 memo (PR 265, merged first; §5.4). One checker behind `#logic_neg_table` (`libXVChecker`); R2's library and `libAVChecker` stay only as compatibility tests (R3Tests). T10 is true and proved (§2). No classical axiom: the new theorems depend on `propext` and `Quot.sound` at most (pinned in `A4Tests`); earlier axiom pins unchanged. `doc/DESIGN.md` and `doc/NEGATION.md` not edited.

## 1. Decisions, theorems and tests

| Item | Where | Notes |
| --- | --- | --- |
| T1 root-directed (B1) | `RootSearch`, `TableChecker.ofRootSearch`, `findAtX`, `rsX`, `ckX` | The enabled roots in table order; for each, the hints whose root it is, then the candidates for that root (`candsAt`), each returned only where `checkX` accepts it. No first tree filtered by root. Subproofs from the fixed library; a disabled root below the top is printed in the tree. `ofRootSearch_isSome`: an enabled root whose search succeeds makes the check succeed. |
| T2 value-free absence (B2) | `AbsenceSearch`, `RootSearch.abs*`, `findAtX` | `ofCheck`/`ofExact` now take an absence search explicitly; `AbsenceSearch.unknown` (nothing, not exact) is what a supplied value-only checker gets, `AbsenceSearch.none` (exact) a library with no root of scope *no result* (R2Tests' `ckV`). |
| T3 specialisation | `RootSearch.sum`, `rsXV`, `rsXV_find_inl` (`rfl`) | The value-facing search of the absence summand is the absence search itself; `valueGuard` is the second summand. |
| T4 no hiding | `libXVChecker_absent_inl`, U3 `u3` | An absence answer is always a left certificate; at `(1, 3)` the value 4 is certified by `valueGuard` and `any` is not. |
| T5 exchange | `NegTableGen.lean` | §3. |
| T6, T7 | inventory (`AbsCases.lean`), U4 `u4` | Recorded as table changes; `AdmA.toX` kept. |
| T8 exactness | `exactRootX`, `findAtX_exact`, `listExact` | §4. `listExact` is now per input (it was one Boolean per checker), so a mixed table is exact exactly where every enabled root's search is. |
| T9 supplied checkers | `compatA` | A checker of R2's library is adapted explicitly; its absence search is mapped and not exact; its exactness transfers only for tables of leaf roots (`guardAtom`, `guardProjAtom`), where `checkX_leaf_iff` shows the two libraries decide the same thing. |
| T10 support two (B3) | `findRefutN_support2` | §2. |
| T11 limits | `u5_u2_three`, `u2_parity`, AbsLibTests T1/T2 | Three rows: "no certificate found" without a hint; certified with `hints ([.freeN 2 [1, 1, 1]])`. Parity needs the `parity` root. |
| T12 inventory | module documentation of `AbsCases.lean` | §5 proposes NEGATION's list from it. |
| Tests U1–U6 | `A4Tests.lean`; earlier test modules | U1 `u1`; U2 `u2_between`, `u2_parity`, `u2_cases`, `u5_u2_three`; U3 `u3`; U4 `u4`; U5 `u5_u2_three`; U6 §3. Also `t10_two`/`twoRows` (multipliers `[2, 1]` found without a hint, through the command too) and the rollback test of the command with `hints`. |

Choices of mine (small, reversible): the command takes supplied certificates as `hints (term)` before an optional `checker`, and refuses both together (a hint list is a proposal to the default checker, not a checker); `freeN`/`parity` candidates try every length of the leading chain of private number bindings, longest first; `letCases` candidates use the same proposers for both subtrees.

## 2. T10: proof shape

**Statement** (`findRefutN_support2`): `refutesN n ρ cs ls = true` and `ls.countP (· != 0) ≤ 2` imply `(findRefutN pairProposer n ρ cs).isSome`, for every `n`.

1. **Shape of the list** (`support_two`): all zeros (impossible: `refutesN_zeros`), one non-zero entry (`unit`; A3's `findRefutN_exact`), or two at `i < j` (`vecAt`).
2. **What two atoms contribute** (`refutesN_pair_iff`, reached through `refutesN_skip` for the leading zeros, `refutesN_pair_cand`): with row coefficients `α, β`, constants `γ, δ`, multipliers `x, y ≠ 0` admitted: `x·α_t + y·β_t ≥ 0` for every unknown `t < n`, and `x·γ + y·δ > 0`.
3. **Signs out**: `x = |x|·sgn x`, so with `a := sgn x·α`, `b := sgn y·β`, `c, d` likewise and `P = |x|, Q = |y| > 0`: `P·a_t + Q·b_t ≥ 0`, `P·c + Q·d > 0`. A candidate `sgn x·v` keeps admissibility (`admits_sgn_mul`).
4. **The two-row lemma** (`two_rows`, pure integers): one row refutes alone (then a single of `pairProposer` does), or there is an unknown `k` with `(|b_k|, |a_k|)` refuting. Proof for `c > 0` (`one_side`; `d > 0` is the mirror): if every `a_t ≥ 0` the first row refutes alone. Otherwise every `t` with `a_t < 0` has `b_t > 0`, and `ratioMax` (a fold over `t < n`, comparing `−a_t/b_t` by cross multiplication `(−a_t)·b_k ≤ (−a_k)·b_t`; transitivity by multiplying through by the positive `b`s) picks `k` with the largest ratio. With weights `(b_k, −a_k)`: where `a_t < 0` by maximality; where `a_t, b_t ≥ 0` trivially; where `a_t ≥ 0 > b_t` because `a_t/(−b_t) ≥ Q/P ≥ (−a_k)/b_k` (both from the hypotheses, by cross multiplication). The constant: `d ≥ 0` trivially; `d < 0` as the last case.
5. **The candidate is proposed**: `|b_k| = |β_k|` is in `1 :: |coefficients of row j|` and `|a_k| = |α_k|` in `1 :: |coefficients of row i|` (`mem_absCoeffs`), with every sign combination; so `vecAt m i j (sgn x·|β_k|) (sgn y·|α_k|)` is in `pairProposer`'s list and `firstOk` finds a refutation.

No division, no choice: nonlinear steps are expanded and normalised by commutativity, then closed by `omega` with products as atoms. Axioms `[propext, Quot.sound]`.

## 3. T5: what changed in earlier replies

Every reply of R1, R2, R3, M1 and M2 is unchanged in outcome and in printed explanation: in every earlier table the first enabled root that applies is the same as before. The only printed text that changed is the command's banner:

* the library list adds `guardProj`, `letCases`, `freeN`, `parity`;
* the default checker's description becomes "the extended library's search, directed by the enabled roots in table order (step A4); exact for the table at an input where every enabled root's search is (…)";
* a supplied checker is described as going "through the compatibility adapter to the extended library (T9)".

Files: `R1Client.lean` (one banner; `c5_evidence` now uses `tableEv_inlLeavesX`), `R1Tests.lean` (four banners), `M1Tests.lean` and `M2Tests.lean` (one banner each). `R2Tests.lean`: `ckV` names its absence search (`AbsenceSearch.none`). `R3Tests.lean`: `Absent libAV` became `Absent libXV` twice; the `libAV` compatibility tests stay. R1Tests `t7_exact` (a supplied exact checker, table `[guardProjAtom]`) keeps "no rule applies" because exactness transfers for leaf-root tables (T9).

## 4. Exactness: where it is and isn't proved

* **Proved, per root** (`findAtX_exact`): `guardAtom`, `guardProjAtom`, `guardProj`, `fail`, `guardJoint` (each has one tree, which the search tries), `letFree` (the subtree procedures `uniP`/`indepP` are complete for `checkAll`/`checkIndep`: `uniG_complete`, `indepP_complete`), and `valueGuard`. A table of these roots answers "no rule applies" where the search finds nothing.
* **Not proved**: `guardBody`, `choice`, `letCases`, `caseZero`, `caseSucc`, `pairFst`, `pairSnd` (their subtrees range over the whole library, searched by proposal), `freeN` (T10 covers support at most two; T8: a complete search for a restricted support doesn't license "no rule applies"), `parity` (one divisor per atom proposed). An empty result with any of them enabled is "no certificate found".
* **Support two** (B3): exact for refutations using at most two atoms, any number of unknowns. Three atoms: not (A3's T1).

## 5. Findings

1. **A case split that returns the private unknown** (`match y with | .zero => … y …`) is refused by `#logic_pairing` with a mismatch; returning the public `x` works (`u2_cases`). Not investigated further: the pairing owner's question.
2. **One private unknown's parity is covered by bounds**: `2·y = 2·x + 1` with `x` public is refuted by `letFree(guardJoint)` at every `x` (the bounds procedure meets the empty interval at the environment). A real parity test needs two private unknowns (`u2_parity`: `2·y = 2·z + 1`, certified `parity2(atom 0, divisor 2)`).
3. A match whose successor branch ignores the predecessor was refused by V4's generator table, so `u2_cases` binds it.
4. **The audit's budget.** With the command on `libXVChecker`, `#audit_generated` (`AuditAll`, `maxHeartbeats 1500000`) exceeds its budget locally (1,831,218k). The cost is check 2's walk (`check2Axioms`), an unmemoised breadth-first walk per root that re-reads every constant of the root's closure; the checker's closure grows from 398 constants (`libAVChecker`) to 2,196 (`libXVChecker`; 376 from `AbsCases`, the extended library's soundness and exactness proofs), a reply's to about 4,573. Fable's ruling (`/mnt/project-files/a4/fable-ruling.md`): memoise check 2's per-constant reads in a separate PR merged before A4 (same output, an equality self-test against the reference walk); do not raise the limit or reshape the checker; report the audit's total with the memo, and return to Fable if it is above about 1,000,000k. A prototype of the memo gave identical results and was about 6 times cheaper over all 14,020 roots. **After the memo (PR 265, merged into this branch):** main's audit alone costs 1,053,542k; with A4 the audit fails at `maxHeartbeats 1000000` and passes at 1,200,000 (and at the real 1,500,000), and the per-root total is 1,080,590k: A4 adds about 27k (+2.6%). Largest roots: `M2Client.between.negChecker` 17,390k (the first walk of the new checker's closure), `R1Tests.qt7`/`qt6.negChecker` about 3,300k each. Fable's addendum: A4 goes to the integrator; the per-constant reachable-set memo gets its own PR; until it lands, a PR that takes the audit above about 1,200,000k returns to Fable; the limit is not raised.
5. The brief's finite evidence for T10 (31,302 and 9,108 pairs) agrees with the proof.

## 6. Proposals

1. **NEGATION.md's rule list from T12**: one table with the columns of the inventory (root, printed tree, demand premises, scope, change of evidence), the seventeen rows of `AbsCases.lean`, and `guardJoint` listed as two rules (top level; bounds under `letFree`).
2. **Exactness in the reply**: name the enabled roots that kept a reply at "no certificate found" (the non-exact ones), so a user sees which root to remove or which hint to supply.
3. **Retire `libAV`/`libAVChecker`** once R4 lands, keeping `Cert.toX` as the compatibility image (REPORT-A3 §6.2).
