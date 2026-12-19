# Report: step S12 (one decision in the pruned visit)

19 December 2026 · brief: `doc/TASK-S12.md` · design: `doc/DESIGN.md` D36; `doc/reports/REPORT-S11.md` F2 · code: `KicsLean/BranchSearch.lean`, `KicsLean/BranchPrune.lean`, `KicsLean/Counters.lean`, `KicsLean/BranchDelivery.lean`, proofs only in `KicsLean/BranchPar.lean`, `KicsLean/BranchRounds.lean`, `KicsLean/DeliveryPolicy.lean`, `KicsLean/Prediction.lean`, `KicsLean/LocalDiscovery.lean`, `Cleap/Tests/K7Rounds.lean` · tests: `Cleap/Bridge/S12Tests.lean` (new) · trace: `doc/TRACE.md` §108

**Status: complete, S12.1 to S12.4.** One function, `bdecide`, decides a node: the children of its probe and the refusal it records, with one evaluation of `preparePost` at a post. The reference visit `bvisit`, the pruned visit `pvisit` and both ghost counters (`pvisitI`, `pvisitC`) call it; none restates the post rule. `pvisit` equals the old definition as a whole pair, residual credits, spent fuel and calls included (H1). Every theorem that mentioned `pvisit` or `precord` kept its statement (H2). The counters equal their old definitions (H3). The reference definition is gone.

- Fable was not consulted: nothing unexpected came up and the brief decided every design question. The two small choices the brief left open are recorded in section 2 (D1, D2).
- No pinned record, counter or audit entry moved, with one tally as the exception: the structural walk of `Cleap/Bridge/E4Boundary.lean` now visits 8 more declarations (14990, was 14982; added 3474, was 3466), the shared decision, the two record functions and `pvisitWith` with their match auxiliaries, which the runtime now reaches. Its verdict (no well-founded recursion in either walk) and the old walk's count are unchanged. Re-pinned (D3). Every `#print axioms` pin in the touched modules built unchanged, as did K7's, P11's, S9's and S10's tables of rounds. No generated declaration was added, so `Cleap/Bridge/AuditAll.lean` needed no re-pin.
- New theorems depend on `propext` at most (`pvisit_eq`, `pvisitI_eq`, `pvisitC_eq`); `bdecide_eq` on no axiom. Pinned in `S12Tests`.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| S12.1, F1: one function from a probe and a branch to the children and the optional refusal; both visits call it | Done | `bdecide` (`KicsLean/BranchSearch.lean`), with `bdecide_eq`: it is `(bchildren S b p, (refusalOf S b p).map (⟨keyOf p, ·⟩))`. `bvisit` is now `(d.1, bnote b r p d.2)` with `d := bdecide S b p`; `pvisit` is `pvisitWith S solver slice n r p (bdecide S n.1 p)` |
| F2: pruning, credit and accounting stay in `pvisit` | Done | `pvisitWith` (`KicsLean/BranchPrune.lean`) takes the decision and does the split, `prune`, the record (`pnote`) and the sums; `bdecide` has no credit argument |
| H1 (S12.2, F3): `pvisit t n r = pvisitRef t n r`, the whole output | Done | Proved as `pvisit_eq_ref` while `pvisitRef` existed (commit 1); kept, after S12.4, as `pvisit_eq`, whose right side is the old body of `pvisit` verbatim (the `let` chain over `bchildren`, `prune`, `precord`), so it is H1 with the reference unfolded |
| H2: every theorem that mentioned `pvisit` or `precord` keeps its statement | Done | No statement changed. Proofs that saw through `pvisit` by unfolding now rewrite with `pvisit_eq` first: in `BranchPrune` (`pvisit_kids`, `pvisit_answers`, `_mono`, `pvisit_refused_mono`, `_reason`, `pvisit_budgetCut`, `pvisit_refused`, `pvisit_weight`, `searchP_covers`' step, `pvisit_noAtom`, `searchP_slice_zero`'s step), `BranchPar` (two), `BranchRounds` (`pvisit_narrowingCut`, `pvisit_cut`, `searchP_stable`), `BranchDelivery` (`pvisit_fst`, `gbfs_ghost`, `gbfs_calls`), `Counters` (`gbfs_ghostI`, `gbfs_inv_le`), `DeliveryPolicy` (`pvisit_fstP`), `Prediction` (two), `LocalDiscovery` (three; see D2), `K7Rounds` (four `simp only` lists) |
| S12.3, F4, H3: counters and delivery | Done | Both ghost visits changed to take the children from the visit's own decision: `pvisitI` (`KicsLean/Counters.lean`) and `pvisitC` (`KicsLean/BranchDelivery.lean`) compute `d := bdecide S n.1 p` once and pass it both to `pvisitWith` and to the counter (`pruneInv … d.1`, `charged d.1`). H3: `pvisitI_eq`, `pvisitC_eq`, each the old definition (`pvisit` beside a count over `bchildren`) |
| S12.4: the old definition retired | Done | `pvisitRef` and `pvisit_eq_ref` removed; `grep pvisitRef` finds nothing in the sources |
| T1: a post that opens a path and is then pruned | Done | `S12Tests.t1_pruned`: `p.0 + 1 ≤ 0` opens `p`; its child pays the fee 2 of its 4, is refuted by the interval closer and dropped (no child, spent +2, calls +1). Contrast `t1_kept` (`p.0 ≥ 1`, kept with 2) |
| T2: a refusal arriving at a result that already has a refusal list | Done | `S12Tests.t2_refused`: a wrong type goes in front of the earlier clash; nothing spent |
| T3: zero available credit | Done | `S12Tests.t3_zero`, `t3_zero_refutable`: the child pays no fee, is not checked (no call), and is kept with 0, even when refutable |
| T4: K7's and P11's tables of rounds, and every counter pin, unchanged | Done | Built with no edit to a statement or value: `Cleap/Tests/K7Rounds.lean` (only its proofs' `simp only` lists name `pvisit_eq` for `pvisit`), P11's tables, `KicsLean/S9Matrix.lean`, `S10Tests`, the pins of `invocations_le_attempts`, `searchP_calls_le`, `delivery`, `kept_share_ge`, `searchP_stable` and the rest |
| Each test against the reference and the expected value | Done | Each T1–T3 theorem pins by computation (`rfl`) both `pvisit = refPVisit` (the old body, spelled out in the test module) and the expected pair; `h3_counters` pins both counters against their old form at T1's node |
| F5: no timing claim | Respected | No measurement taken; the docstrings say so |
| F6: cost policy unchanged | Respected | `prune`, `fee`, `refute`, `split` untouched |
| Acceptance 1: no reference definition remains | Done | |
| Acceptance 2: no pinned record, counter or audit entry changes | Done, one tally re-pinned | The audit's verdicts and counts are unchanged (`lake test`: 18810 declarations, no violations; coverage 2158 / 7440 / 6 / 72, all checked). The E4 walk's size pin grew by the 8 new runtime declarations (D3) |
| Checks of `doc/CHECKS.md` | Done | `lake build --wfail` (594 jobs), `lake test` (R9: 2 uses, both on the exception list), `lake exe inventory` (455 modules, the new test module listed), `lake exe coverage` |

## 2. Findings

**F1. The proof's shape.** `bdecide` matches on the probe; at a post it matches on `preparePost S b.map a` and returns the child or the keyed refusal, and every other probe falls through to `(bchildren S b p, (refusalOf S b p).map (⟨keyOf p, ·⟩))`. `bdecide_eq` is four lines: split on the probe, and at a post on the prepared result (`cases` abstracts every occurrence at once, so no equation is needed, unlike S11's proof). The record was split the same way: `bnote` and `pnote` take the decided refusal instead of computing `refusalOf`, and `brecord_eq_bnote`, `precord_eq_pnote` are `generalize` on the refusal then `rfl`. H1 is then `simp only [pvisit, pvisitWith, bdecide_eq, precord_eq_pnote]`; `bvisit_eq` (S11's W1) became `simp only [bvisit, bdecide_eq, brecord_eq_bnote]`. H3 is the same `simp only` with the counters' definitions.

**F2. What the proofs relied on.** About thirty proofs saw through `pvisit` definitionally: `show (precord S n r _).refused …` against `(pvisit …).2.refused`, `rfl` for `(pvisit …).1 = kept …`, and terms of `prune` membership used where `pvisit` membership was expected. With `bdecide` matching on an opaque probe, none of these unfold any more, so each now rewrites with `pvisit_eq` first (a one-line `rw`, or `by rw [pvisit_eq] at h; exact h` for a term). No proof needed a new idea; no statement changed. This is the same cost as S11's: a later change to the body of `pvisit` touches `pvisit_eq` and nothing else.

**F3. F4's list.** Every path that recomputed children alongside the visit:

| Path | Before | Now |
| --- | --- | --- |
| `pvisitI` (invocation counter, `Counters`) | `bchildren` for the counter, then `pvisit` (which decides again) | one `bdecide`, shared by the visit and the counter; `pvisitI_eq` |
| `pvisitC` (charged-children counter, `BranchDelivery`) | `pvisit`, then `chargedAt` (`bchildren` again) | one `bdecide`, shared; `pvisitC_eq` |
| `kept`, `keptP`, `chargedAt` (`BranchDelivery`, `DeliveryPolicy`) | specifications over `bchildren`, used only in statements | unchanged: they are not visits and are not run by the search; `pvisit_fst`, `pvisit_fstP` relate them to the visit by `pvisit_eq` |

So no path is listed as still computing twice. D36's wording can say the children and the refusal of a post come from one prepared value in both visits and in both counters (proposal 1). Nothing here is a claim about evaluation counts at run time (F5); the statement is about the definitions.

**D1 (a choice the brief left open): the record takes the decided refusal.** F1 shares the children and the refusal; the record (`brecord`, `precord`) computed the refusal again from `refusalOf`. To avoid a second preparation through the record, the visits record through `bnote`/`pnote`, which take the decision's refusal. `brecord` and `precord` stay, unchanged, as specifications: every statement that mentions them keeps its meaning, and `brecord_eq_bnote`, `precord_eq_pnote` relate them. Reversible by deleting the two `note` functions and their lemmas.

**D2 (outside the brief's file list): three proofs in `KicsLean/LocalDiscovery.lean`.** It uses `pvisit` definitionally (`rfl` for `kept`, a `show` through `precord`, a `prune` membership as a `pvisit` membership), and the brief's list of editable files omits it. No sibling brief owns it. Each proof now rewrites with `pvisit_eq` (or uses `pvisit_fst`); no statement changed. Likewise the new test module needed one line in `Audit/Inventory.lean` (the inventory requires every module listed; E7 edits `Audit/`, so whichever merges second keeps both lines).

**D3 (acceptance 2 and the walk's size): re-pinned.** `Cleap/Bridge/E4Boundary.lean` pins how many declarations the audit's structural walk visits from generated code. The shared function that F1 asks for is new runtime that every visit reaches, so the count can't stay the same without restating the post rule in place. The pin is a tally that grows with the runtime (re-pinned by S10, P10, P11 and G1 for the same reason), not an audit verdict, so it was re-pinned; the verdict it carries did not change.

## 3. Proposals

1. **D36 wording:** replace "in the pruned visit (`pvisit`), and in the counter and delivery paths that restate it, they agree by the definition's purity and are reached twice" with "since step S12 both visits and both ghost counters take them from one decision (`bdecide`); equal pure results establish no count of evaluations." (Not edited here: the brief forbids editing `doc/DESIGN.md`.)
2. **The `kept`/`keptP` duplicates:** `kept` (fixed slice) and `keptP` (any policy) are one definition at two parameter types, each with its `pvisit_fst*` lemma. `kept` could be `keptP` at `FeePolicy.slice`, with no statement change. Small, not urgent.
