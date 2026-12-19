# Report: step S11 (one preparation per visited post)

19 December 2026 · brief: `doc/TASK-S11.md` · design: `doc/DESIGN.md` D36, Q27; `doc/reports/REPORT-S10.md` F4 · code: `KicsLean/BranchSearch.lean` · tests: `Cleap/Bridge/S11Tests.lean` (new), `Cleap/Bridge/S10Tests.lean` (one comment) · trace: `doc/TRACE.md` §101

**Status: complete, S11.1 to S11.4.** `bvisit` evaluates `preparePost` once at a post and takes both the child and the refusal from that one result. It equals the old visit as a whole pair (W1), the round is unchanged by rewriting (W2), and every theorem that mentioned `bvisit` kept its statement (W3). The old visit is gone.

- Fable was not consulted: nothing unexpected came up, and the brief decided every design question.
- No pinned record or audit entry moved. The audit counts, the structural walk of `Cleap/Bridge/E4Boundary.lean`, `Cleap/Bridge/AuditAll.lean` and every `#print axioms` pin built unchanged. No generated declaration was added, so `AuditAll` needed no re-pin.
- New theorems depend on `propext` at most (`bvisit_eq`, pinned in `S11Tests`).

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| S11.1: the new definition beside the old (U1) | Done | `bvisit` (new) and `bvisitRef` (the old body, renamed) side by side in commit 1 of the PR |
| W1 (S11.2): `bvisit t b r = bvisitRef t b r`, the whole pair (U2) | Done | Proved as `bvisit_eq_ref` while `bvisitRef` existed; kept, after S11.4, as `bvisit_eq`: `bvisit S t b r = (bchildren S b p, brecord S b r p)` with `p` the probe. That right side is the old body of `bvisit` verbatim, so it is W1 with the reference unfolded, not a projection |
| W2 (S11.3): one round and the staged search, by rewriting | Done | `bbfs` calls `bvisit` (the loop now runs the new visit). `bbfs_succ_cons`, `bbfs_succ_nil`: each step of the round is the step it took before, by `simp only [bbfs, bvisit_eq]`. `searchB` and every search built from rounds (staged and refining runs) are defined over `bbfs` and needed no edit |
| W3: every theorem that mentioned `bvisit` keeps its statement | Done | All are in `KicsLean/BranchSearch.lean`: `bbfs_mono`, `bbfs_refused_reason`, `bbfs_covers`, `bbfs_answers_inv`, `bvisit_sim` (and through it `bbfs_sim`), `searchB_root_iff`. No statement changed; six proofs now rewrite with `bvisit_eq` where they used to unfold `bvisit`. No other module names `bvisit` |
| S11.4: the old definition retired | Done | `bvisitRef` and `bvisit_eq_ref` removed; `grep bvisitRef` finds nothing in the sources |
| T1: refusing, opening, dead-field posts, equal results | Done | `S11Tests.t1_refused` (wrong type), `t1_opens` (opens `p`), `t1_dead` (dead field), plus `t1_decided` (map unchanged) and `t1_value` (a non-post probe). Each pins, by computation (`rfl`, the kernel evaluating both sides), equality with the reference pair and with the expected value. The input result already holds a refusal, five nodes and a narrowing cut, so order and counts are checked. Written against `bvisitRef` before W1; after S11.4, against the same pair spelled out (`refVisit`) |
| T2: P11's and S10's tables of rounds unchanged | Done | Built with no edit: `KicsLean/S9Matrix.lean` (`i2`, `i3`, `i4`, `z7_*`, `z8_*`), `S10Tests.i6_search`, P11's and K7's round tables, every `decide +kernel` view over `searchB` |
| U3: no claim about evaluation counts | Respected | No measurement was taken; the docstrings say so |
| U4: budgets unchanged | Respected | No bound, fee or schedule fact was touched; `pvisit` and its counters are untouched (section 2, F2) |
| Acceptance 1: `bvisitRef` gone | Done | |
| Acceptance 2: no pin moved other than by the removed name | Done | Nothing moved at all: the removed name was never pinned |
| Checks of `doc/CHECKS.md` | Done | C1, C2 (`lake build --wfail`, 573 jobs), C3 (`lake test`: 18345 declarations, no violations; R9 unchanged), C6, C7, CI1 (`lake exe inventory`, the new test module listed), CI2 (`lake exe coverage`) |

## 2. Findings

**F1. The proof's shape.** `bvisit` matches on the probe. At a post it matches on `preparePost S b.map a`: `.ok D'` gives the one child `⟨D', (g, a) :: b.log⟩` and the record with nothing refused; `.refused why` gives no child and the record with `⟨g, why⟩` in front. Every other probe falls through to `(bchildren S b p, brecord S b r p)`, so W1 is `rfl` there. At a post, the proof splits on the prepared result *with its equation* and rewrites `bchildren`, `refusalOf` and `brecord` with it. Splitting without the equation fails: `cases` replaces the prepared result in the new visit but not inside the unfolded old one. The record's refused list is `reason?.toList.map (⟨g, ·⟩) ++ r.refused` in the old visit, which is `r.refused` for `.ok` and `⟨g, why⟩ :: r.refused` for `.refused`; the node count is `r.nodes + 1` in both. The proof is eight lines.

**Where the two paths could have differed, and didn't.** (a) The key of the refusal: the old record took it from `keyOf (.post g a) = g`, the new from the pattern; equal by definition. (b) The order of refusals: both put the new one in front. (c) The node count: both add one at every probe, refused or not. (d) The reason: `refusalOf` is `(preparePost S b.map a).reason?`, the same value the new visit matches on, so the reason recorded is the one that dropped the child (this was X8's agreement, `S10Tests.x8`). (e) Answers and flags: a post records neither, in both. Nothing else is in the pair.

**What the proofs relied on.** Six proofs about `bbfs` used to see through `bvisit` by definitional unfolding (they matched `x ∈ (bvisit …).2.answers` against `brecord` lemmas). With a match in the body, unfolding gives the match, not `brecord`, so these proofs now rewrite with `bvisit_eq` first (`simp only [bbfs, bvisit_eq]` at a step). Only proofs changed. This is the cost of the refactor: a later change to the body of `bvisit` touches `bvisit_eq` and nothing else.

**F2. The pruned search computes the preparation twice too.** `pvisit` (`KicsLean/BranchPrune.lean`), the visit of `pbfs`, the running pruned search, has the same shape as the old `bvisit`: `bchildren S n.1 p` and `precord S n r p`, which evaluates `refusalOf` again. So do the visits of the counter and delivery modules, which restate it (`KicsLean/Counters.lean`, `KicsLean/BranchDelivery.lean`). The brief scopes S11 to `bvisit` (W1), so these are unchanged. The same refactor applies there, with one equation like `bvisit_eq`. It would touch more proofs: steps in `BranchPrune`, `BranchPar`, `BranchRounds`, `Counters`, `BranchDelivery`, `DeliveryPolicy`, `Prediction` and `Cleap/Tests/K7Rounds.lean` unfold `pvisit` or match `precord` definitionally. Proposal 1.

## 3. Proposals

1. **The pruned visit (F2):** apply the same refactor to `pvisit`, with `pvisit_eq` as its W1 and the same test cases, in a step that may touch the modules listed in F2. Or record that only the reference round prepares once.
2. **D36 wording:** where the design says the children and the refusal of a post come from one prepared value, say "in `bvisit` since step S11; in `pvisit` by agreement" until proposal 1 is decided. (Not edited here: this brief forbids editing `doc/DESIGN.md`.)
