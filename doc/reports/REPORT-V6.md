# Report: step V6 (a case whose branches recur; a recursive scrutinee, by hand)

18 December 2026 · brief: `doc/TASK-V6.md` · design: `doc/DESIGN.md` D34, D38, L15, L16, Q26 · code: `Cleap/Bridge/CaseRec.lean` (new) · tests: `Cleap/Bridge/CaseRecTests.lean` (new) · trace: `doc/TRACE.md` §70

**Status: V6.1 to V6.3 complete; V6.4 waits for step V5** (the brief's order). Every rule is proved in the kernel with at most `propext`; every example is paired against the generated program (`q.L`), not only against a predicted family.

> **A case whose branches recur is complete at the generator's one-fuel prediction, in both stages.** Stage one (`CmpF.caseF`, L1) takes the scrutinee at one target and the branches over families; fuel is taken for the branch used and raised by one. Stage two (`CmpF.caseRec`, L6) takes a refining scrutinee family. Astra's hazard is real (L5, a kernel-checked counterexample to a proof that fixes the predecessor where the scrutinee was first covered), but it is a hazard for the **proof**, not for the **prediction**: the one-fuel target `k ↦ caseL k (TZ k) (TF k) (TS k)` is right. What closes the gap is a lemma about the case, not about the query: the branch a case selects is stable along the term order, and the selected predecessor refines with it (`csel_approx`). With the branch monotone in its predecessor as well as its fuel (`BodyMono`), the first of W5's routes works, with no `let`.

## 1. Criteria, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| L1, the rule of W1 | Done | `CaseRec.CmpF.caseF`: scrutinee in `Cmp` at `ts`, support under the environment's support (as `Cmp.caseC`), branches in `CmpF` over refining families; conclusion at `k ↦ caseL k (TZ k) (TF k) ts`. Axiom-free (pinned) |
| L1's soundness companion | Not missing | `Snd.case` is stated per fuel and already takes any branch terms; `CaseRec.Snd.caseF` records the family form as a one-line instance |
| L2, monotonicity of the lifted case | Done | `CaseRec.caseL_mono_all` (fuel, zero branch, successor branch, scrutinee, jointly), beside `recL_mono_all`, from `caseG_mono_all`; `caseL_refines` for the family. Axiom-free (pinned) |
| L3, `caseRec` | Done | `caseRec_toRef` (the matcher through `IsCaseL.toRef`, all fields `rfl`), `caseRec_cmpF` (by `CmpF.caseF`), `caseRec_snd` (by `Snd.case`), `caseRec_paired`, `caseRec_covered` (one application of `covered_of_cmpF`; every other argument generated: `caseRec.good`, `.typed`, `.keyCons`, `.legal`, `.bbranching`) |
| L4, a failing zero branch | Done | `caseFail` (`match x with \| 0 => failed \| p + 1 => p + p`): `caseFail_paired`; `caseFail_obs_succ`: every joint answer is read where the unknown is a successor and equals the successor branch's value; `caseFail_answers_zero` (non-vacuous: `x = 1` answers 0). The failing branch is paired by `Cmp.failed` at any target and never asked for fuel |
| M1 | Done, unchanged | `PairGenTests.lean`: `#logic_pairing caseRec` still refused with V4's message (pinned; the generator is not edited before V6.4) |
| M2, a case on the predecessor nested in a recursive branch | Done, paired | `caseNestRec`: `match x with \| 0 => 0 \| p + 1 => add (match p with \| 0 => 1 \| q + 1 => q) p`. The reader binds the inner case by `let` (`recCallOf`); its target depends on fuel, so the `let` is `CmpF.letF` over `Cmp.caseC` at fuel 1 (raised by `Cmp.toF`), and its comparison comes from `caseL_mono_all`. `caseNestRec_paired` |
| L5, the hazard | Done | `caseHaz_hazard` (by the kernel): under `x = 1` the scrutinee `x + x` selects the successor at fuel 1 and at fuel 2 with predecessors reading `⊥` and `1`; the branch `p` demands exactly that; the one-fuel prediction reads `1` at fuel 2 |
| L6, stage two's rule with an example | Done (route 1) | `CaseRec.CmpF.caseRec`; `caseHaz` (`match x + x with \| 0 => 0 \| p + 1 => p`) paired against its program (`caseHaz_paired`). `csel_approx` (axiom-free), `CmpF.caseRec` (`propext`, from `max`) |
| L7, M3, M4 (V6.4) | **Pending** | After V5 merges |
| CHECKS | Done for V6.1–V6.3 | `lake build --wfail`, `lake test` (the audit), `check-forbidden`, `check-classical`, `test-checks` |
| TRACE §70 | Done | |

## 2. Design findings

**F1. The hazard of W4 is real, and it is a hazard for the proof only** (D38, Q26). `caseHaz_hazard` shows a predecessor that refines strictly between the fuel at which the scrutinee is first covered and a larger one, with a branch that demands the difference. A completeness proof that keeps the first predecessor and raises only the branch's fuel can never reach the observation: at every fuel the branch over that predecessor reads `⊥`. What it would have cost to miss: a rule with premises "scrutinee in `CmpF`, branch refines in fuel" is **not provable**, and an emitter written against it would have produced goals no side-goal solver closes. Nothing is wrong with the prediction: the generator's single fuel threads through scrutinee and branch alike, and the theorem `CmpF.caseRec` concludes at that prediction exactly.

**F2. W5, the first route worked, and it needs one generic lemma, not a premise per query.** Two observations carry it. (i) `csel_approx`: along `Approx`, the branch selected under one valuation is selected again (approximation is structural: choices and guards keep their identity, a hole is approximated only by itself), and the selected predecessor approximates the new one. So "the constructor is stable from some fuel" and "the predecessor at the smaller fuel approximates the one at the larger" are theorems about the case, given that the scrutinee's family refines. (ii) The branch must be monotone in its predecessor as well as its fuel: `BodyMono TF`, the premise `LetCmp.of_mono` already uses, and which `recL_mono_all` and `caseL_mono_all` discharge for every generated branch. The second route (factor through `let y := s` and reuse `CmpF.letF`) wasn't needed: the reader doesn't read a scrutinee that way (`Extract.lean`, S3: `caseNat (rec d) …`), and the route would cost a renaming lemma for `CmpF` (the branches move under one more binder; `Derives.rename_iff` covers the source, nothing covers `Env.Le` against `envOf` under a renaming yet). The direct rule is shorter than that lemma.

**F3. Stage one is stage two at a constant scrutinee, but asks less** (`CmpF.caseF_of_caseRec`). At a constant scrutinee the predecessor never changes, so refinement of the branch in fuel at each predecessor suffices; stage two needs monotonicity in the predecessor. Keeping both rules lets the emitter ask the weaker premise where it can. Since every generated branch is monotone in its argument anyway (F2 ii), the emitter could use `CmpF.caseRec` for both; the difference is in what a hand proof owes.

**F4. Should the reader read a recursive scrutinee as a `let`?** No, on this evidence. The rule needs no `let`, the soundness side needs nothing new (`Snd.case` at each fuel), and a `let` would change the source term a reader shows the user, for no gain in what is provable. The reader already binds a recursion's non-variable argument by `let` (`recCallOf`), and M2 shows the two compose: a case inside such a bound term is `CmpF.letF` over a case.

**F5. W1's fuel.** The rule takes the branch's fuel `j` and concludes at `j + 1` (stage two at `max i j + 1`): one level more so that a hole scrutinee is narrowed (`caseL_sel_zero`/`_succ` need fuel `n + 1`). The unused branch is never asked for anything (W2): `caseFail`'s zero branch is `Cmp.failed`, which holds at every target.

**F6. The case's fuel inside a recursion's step.** The generated matcher is called at the program's fuel, so a case nested in a recursive branch has a fuel-dependent target (`innerT j p = caseL j …` in M2). The emitter's `fuelFree` test will route such a bound term through `CmpF.letF`, whose comparison needs `caseL_mono_all`: the monotonicity solver must learn the case (one row) before V6.4 accepts M2's shape.

**F7. Cost so far.** `CaseRec.lean`: about 120 lines of proof for two rules, one monotonicity lemma and the selection lemma; no change to any existing statement. The hand examples are 20–30 lines each, of which the `toRef` lemma is the same five lines every time (the generator already emits it as `M.toRef_case`).

## 3. Proposals to `doc/DESIGN.md`

- **P1. Q26, the case.** Record that both stages are proved as rules: stage one (`CmpF.caseF`) and stage two (`CmpF.caseRec`). Stage two's premises are refinement of the scrutinee's family, its uniform support, and monotonicity of the successor branch in fuel and predecessor (`BodyMono`), which the generic monotonicity lemmas discharge.
- **P2. D38, the single fuel.** Add: one fuel for scrutinee and branch is sound for completeness because selection is stable along the term order (`csel_approx`); a proof must move the predecessor with the fuel, not keep it (L5).
- **P3. The emitter for a recursive scrutinee** is now one rule away, not a research question: dispatch on `fuelFree` of the scrutinee, `CmpF.caseF` when it is, `CmpF.caseRec` when it isn't, with the support of the scrutinee's family by `Supp.recL` and the branch's `BodyMono` by `recL_mono_all`/`caseL_mono_all`. W6 keeps it refused in V6.4; a later step can lift that.
- **P4. Keep the reader's reading of a scrutinee** (F4).
