# Report: step R4 (every selection, a computed result, a generated witness)

20 December 2026 · brief: `doc/TASK-R4.md` (PR 260) · design: `doc/DESIGN.md` (not edited) · library: `Cleap/Bridge/ValRule.lean`, `Cleap/Bridge/WitnessLaw.lean` (new), `Cleap/Bridge/NegTable.lean`, `Cleap/Bridge/AbsSearch.lean`, `Cleap/Bridge/Binder.lean` · generators: `Cleap/Bridge/GraphGenPair.lean`, `Cleap/Bridge/NegTableGen.lean`, `Cleap/Bridge/GraphGen.lean` · tests: `Cleap/Bridge/R4Tests.lean` (new) · trace: `doc/trace/R4.md` · Fable's ruling 1 on R4 (no escalation): `/mnt/project-files/r4/fable-ruling.md`; ruling 2 (the audit budget, no escalation): `/mnt/project-files/r4/fable-ruling-audit.md`; ruling 3 (R4.5 after A4 merged first, no escalation): `/mnt/project-files/r4/fable-ruling-r45.md`.

**Status: R4.1 to R4.6 complete; A1 to A4 proved; T1 to T8 pass.**
- Axioms are `propext` and `Quot.sound` only (pinned in `R4Tests`). `bounded.negSound` lost `Quot.sound` when M1 moved onto `ofNumSel`.
- `M1Client.lean` is byte-identical. `M2Client.lean` defines no witness (82 lines, builds alone).
- PRs:
  - PR 265 (audit check 2 memo, merged before R4);
  - PR 267 (R4.1 to R4.4);
  - the next PR (R4.5, R4.6, this report).

## 1. Design findings

**F1. S5's premise is a reader with a soundness lemma, not a property of the result's function.** The rule needs every preimage of the requested value. That comes from three pieces:
- **`img?`.** A structural reader of the result, `Tm Δ c → Val c → Option (ImgRes Δ)`, where `ImgRes` is `outside | any | var x w`.
- **`img?_sound`.** At a total derived value, what `img?` reads holds of the environment.
- **`pre?`.** This interprets the reading under the private binder. The binder gets the preimage `point v`. A public variable says nothing (`any`) or puts the value outside.

Each grammar case needs only its constructor's inversion lemma (`Derives.var_iff`, `nzero_iff`, `succ_iff`) and `Total.le_eq`. A third result shape must supply the same two things: a reader case and its inversion. A shape with several preimages, such as `max`, would need `ImgRes` to carry a finite set of points, with `valueGuard` checking each one. A shape with no computable preimage gives `any` and no exclusion.

**F2. The reader must be structural over a general context.** The first version read `Tm (b :: Γ) c` directly. Lean compiled it by well-founded recursion, which is irreducible, so `#logic_neg_show` could not reduce `M1Client`'s statuses. The fix keeps `M1Client` unchanged:
- `img?` is over any `Δ`;
- the binder-specific part is a separate, non-recursive `pre?`.

The witness law follows the same discipline (`afterLead`, `resVal`).

**F3. S4 needed nothing beyond the four statements.** These are `holeB_numB_dec`, `holeB_numB_readBack`, `holeB_numB_set` and the status equalities `reply_status_eq` / `replyAny_status_eq` / `tableEv_congr`. Two consequences:
- The old hole-binder query is kept only in `R4Tests` (`oldBounded`), as the comparison.
- E12 made `gn` a synonym of `num`, so `num_eq_gn` is now `rfl`.

**F4. `applies` is syntactic** (no STOP). The translation `srcLin` refuses only on two syntactic grounds: an atom that does not read `y`, or a zero coefficient of `y`. `split`'s coefficient and its "reads `y`" flag are independent of the environment (`split_coeff`, `split_yreads`). So `applies` is a Boolean over the term, and `law_decides` shows that wherever it holds, at a total environment, the law never answers `noLaw`.

**F5. A body with no private binder gets no value rule.** `twoPub` returns a public variable, with no `let y := free`. The value rules certify nothing there, and the command says so by name (ruling 1's refusal, downgraded to a message line as the ruling allows, after it tripped step A4's tables), so its table is `[guardAtom, letFree]`. `outsideImage` would be sound for it too (value ≠ that variable). This is P1.

**F6. The audit budget was spent before R4.** `Cleap.Bridge.AuditAll` was at about 1.45M of its 1.5M heartbeats on `main`, and R4's tests pushed it over (1.57M).
- **Cause.** Check 2 (`check2Axioms`) walked each definition's closure afresh, a third of the cost.
- **Fix: PR 265.** It reads the same axioms through check 3's memoised walk, now `axiomsWalkBy`.
- **Evidence.** `#audit_check2_equal` showed the memo equal to the reference on all 14,020 roots.
- **Result.** `main` dropped to 1.05M.
- **Next cost.** Check 1, `runComp` and G1 are about 890k (P4).

**F7. A4 merged first, so R4.5's summary is off the command's path.** From A4 on, `#logic_neg_table` uses `libXV` and the search by root `rsXV` (`AbsCases.findAtX`: candidates, then `checkX`). R4.5's summary (`admCertS`, `rootCertS?`) serves `libAVChecker` and `libRootChecker` (supplied checkers, through A4's adapter) only. `admCertS_eq` and `rootCertS?_eq` (A4) are stated against step A1's scan. S10 is not implemented on the command's path. Fable's ruling 3: refreshing R4.5 means rebased, building and re-pinned, not re-targeted at A4's library (outside R4's edit list and scope, and K5 forbids sharing a summary between proposer and checker without an agreement lemma). P5 proposes S10 on `findAtX`.

## 2. T6: atom inspections, before and after S10

**These are counts on the compatibility path** (step A1's library: `libAVChecker`, `libRootChecker`), not on the command's path since A4 (F7). `R4Tests` evaluates models of the two searches' atom inspections (`oldInsp`, `newInsp`) on a chain of five leading atoms.

| Chain | search before | after | one root request (`guardBody`) before | after | full listing before | after |
| --- | --- | --- | --- | --- | --- | --- |
| all true | 20 | 5 | 14 | 4 | 20 | 10 |
| the first false | 1 | 1 | 14 | 4 | 16 | 6 |
| the last false | 6 | 5 | 5 | 4 | 11 | 10 |

How the counts arise:
- **Before.** For `n` true atoms, `admCert?` costs `n + n(n+1)/2`: the head, then the whole remaining chain, at every guard.
- **After.** `admCertS` scans once to the first false atom and carries `known` down the chain.
- **A full listing still costs more than one search.** Each root request starts a fresh call, so the summary is not reused across roots (Fable's ruling). Reusing it there is P2.
- **The command's path as it stands** (A4's `findAtX`, read from the source, not counted by a model): `guardJoint` scans the chain once (`anyFalse` over `leadAtoms`); `letFree` scans it twice per call, once to propose (`letFreeP`, the bounds procedure) and once to verify (`checkX` → `checkAll`). The double scan is deliberate under K5: admissibility is the check, whatever found the certificate.

## 3. The three-column table

| Item | Generated | Proved by hand (library) | Proposed |
| --- | --- | --- | --- |
| R4.1 selections (S1, S2, S3) | selection record for every non-empty selection; `second`, `twoPub`, `noPriv` through both commands | `NegQuery.ofNumSel` (M2) | P1: value rules for bodies without a private binder |
| R4.2 one route (S4, A1) | M1's `bounded` on `ofNumSel`; `bounded.input`, `input_env` | `holeB_numB_dec`, `_readBack`, `_set`; `reply_status_eq`, `replyAny_status_eq`, `tableEv_congr` | none |
| R4.3 image (S5-S7, A2) | `outsideImage` among the command's roots; a message line naming the value rules where the reader reads nothing | `img?`, `img?_sound`, `pre?`, `pre?_sound`, `valGuard_excl`, `outImage_excl` | a finite-preimage `ImgRes` for non-injective shapes (F1) |
| R4.4 witness (S8, S9, A3) | `q.witness?` (source), `q.witness?_complete` where `applies`; `q.replyAny` passes the source; replies say *generated* | `law`, `applies`, `law_decides`, `witness?_sound`, `witness?_complete`, `source_complete`; `Provenance` `supplied` or `generated` | P3: the readable existence (`exists_iff`) generated from the law |
| R4.5 summary (S10, A4) | the compatibility checkers (`libAVChecker`, and `libRootChecker` on `rootCertS?` behind supplied checkers); not the command's own search since A4 (F7) | `firstFalse`, `admCertS`, `admCertS_eq`, `rootCertS?_eq` | P2: a summary shared across root requests; P5: S10 on A4's `findAtX` |
| R4.6 roots (S11) | every listing in a status | `firstPerRoot`, `firstPerRoot_nodup`, `firstPerRoot_roots`; `listingOf` keeps one tree per root | none |

## 4. Deviations and forced changes (T8)

- **PR packaging.** R4.1 to R4.4 are in one PR (267). PR 1 waited for PR 265, the audit budget fix (Fable's ruling 2). R4.5 and R4.6 are in the second PR.
- **Messages and counts forced by S1, S4, S8 and S9.** Statements, certified, excluded and refused requests, trees and client sources are otherwise unchanged.
  - The library's rule list includes `outsideImage` (M1Tests, M2Tests, R1Tests, R1Client).
  - Each table adds `witness?`, and `witness?_complete` where the law applies.
  - Registration and rollback counts, and client views (`bounded` 34 lines, `between` 32), change accordingly.
  - A `#logic_neg_table` message has a `witness:` line.
- **Restated.**
  - `.hasResult` pins carry their provenance (`M1Tests.n3`, `R3Tests.t1_at2` *supplied*; `M2Tests.f2`, `t2` *generated*).
  - `R3Tests.t2`: the generic `replyAny` with no source is still "no rule applies". The generated `bounded.replyAny` now finds 2.
  - `R4Tests.a1_status` passes `bounded.witness?` to the old query's reply.
- **Refusals.** M1's `second`/`twoPub` refusals and M2's `noPriv` refusal are now acceptances (S1). G1's unnamed-public refusal names the closed request (S2).
- **Merged after A4 (PR 266).** The generator uses `libXV`; `statusAt` passes A4's per-input `listExact`. Ruling 1's refusal by name of value rules over unread bodies became a message line (the ruling's fallback): A4's tables enable `valueGuard` over bodies with several private unknowns. `A4Tests.u3` is restated: at `(1, 3)` the absence reply carries the generated witness 1 (R4.4), not "no rule applies".
- **Removed.** The value library's `resVar?`, `le_of_resVar`, `isHere` and `get_isHere` are gone, replaced by the image reader.

## 5. Proposals for Tim

| # | Proposal |
| --- | --- |
| P1 | Let `outsideImage` read bodies with no private binder (`twoPub`: a public result `w`; value ≠ `w` is outside). The reader already handles public variables; only `readsImage` and `outImage` need a non-`let` case. |
| P2 | For A4: share the leading-atom summary across the root requests of one listing (here each request starts a fresh call). It needs an agreement lemma that the summary depends only on the environment and the chain. |
| P3 | Generate the readable existence (`∃ v, … ↔ lo ≤ hi`) from the law. Today `M2Tests.exists_iff` proves it by hand from `graph_iff`. |
| P4 | For the integration thread: the audit's next cost is check 1, `runComp` and G1 (about 890k of the 1.05M on `main`). Splitting the job (E5.5) is theirs to schedule. |
| P5 | S10 on the command's path (A4's `findAtX`): share the leading-atom summary only on the proposal side, or across the candidates of one call; never between proposer and checker without an agreement lemma (K5; S10's own rule; Fable's ruling 3). |

The step stopped nowhere. Fable's STOP conditions did not trigger:
- `M1Client` is unchanged;
- `applies` is syntactic;
- no classical axiom appears;
- `decide +kernel` stays practical;
- the GraphRead, Extract, RuleLib and RootChecker structures are unchanged.
