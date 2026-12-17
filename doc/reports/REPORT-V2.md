# Report: step V2 (pairings for recursion, checked conditionals and `=:=` beside atoms)

17 December 2026 · brief: `doc/TASK-V2.md` · design: `doc/DESIGN.md` D34, D35, D37, D38, L15, L16, L23 · code: `Cleap/Bridge/V2Regressions.lean`, `PairCompleteF.lean`, `AtomPairedGenF.lean`, `PairRec.lean`, `PairRecGen.lean`, `PairChecked.lean` (new) · trace: `doc/TRACE.md` §41

**Status: in progress.** This report covers V2.0, V2.1 and V2.2 (V3, V4 on T2's query, V5, V7). Bind guards (V2.3) and the reader (V2.4) follow in later PRs; their rows say *open*. The vocabulary follows `doc/TYPE-TERMINOLOGY.md` (well-typed valuations, typing contexts).

> **A recursive query is paired from the per-former rules alone.** `mixQ_paired` gives the joint pairing of `mixG (one ? two)`, whose step adds the predecessor to the recursive result, with its source recursion. The proof uses `Snd.recNat`, `CmpF.recNat`, the v1 rules and `paired_ofF`, with no computation of the program's meaning. The mutant `mixQM`, which takes the recursive result from an independent copy of the scrutinee's choice, answers the mixed value 2 and is refuted (`mixQM_unpaired`). The eight pairings of step N4 follow unchanged from `paired_ofF`.

Every theorem depends on at most `propext` and `Quot.sound`, and the axioms are pinned. Fable's design (consulted 17 December) is followed; nothing needed escalation.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| T1 zero coefficient | Pinned. The atom reads its operand even at coefficient 0, at source and target: `let x := failed` has no answer; with `x` free the answer is 0, `x` unconstrained | `zeroF_row`, `zeroFree_row`, `zero_sems`, `zeroF_no_obs`, `zeroFree_obs` |
| T2 mixed histories | Pinned: exactly 1 and 3 at source and target; the mixed value 2 is not observed | `mixQ_answers`, `mix_obs`, `mix_unmixed` |
| T3 call-time choice | Pinned: exactly 2 and 5 | `mixLet_answers`, `mixLet_obs` |
| V1 | Done | `Cmp.toF`, `CmpF.mono`, `pval_mono` (no axioms) |
| V2 | Done: `paired_ofF`; the eight v1 pairings re-derived unchanged | `AtomPairedGenF` |
| V3 | Done | `Snd.recNat`, `CmpF.recNat` (`PairRec`) |
| V4 | Done on T2's query (`mixQ_paired`); `sumTo` waits for V2.3 (its source uses `=:=` on a compound term) | `PairRecGen` |
| V7 | Done | `mixQM_unpaired` |
| V5 | Done: `Snd.checked`, `CmpF.checked` and the mirror-image rules for the other operational order; `2 − 1` (exactly 1) and both orders of N3's free/failed example (empty) paired from the rules | `twoMinusOne_pairedA`, `afbf_pairedA`, `afbF_pairedA` (`PairChecked`) |
| V6, V8, T4–T6 | Open | |

## 2. Design findings

**F1, `CmpF` beside `Cmp`.** `CmpF` should stay beside `Cmp`, not replace it. `Cmp` at one fuel is the common case (every non-recursive former), `Cmp.toF` lifts it in one line, and the eight v1 pairings needed no change. Only a recursion (and a rule above one) needs the fuel chosen per derivation; `CmpF.mono` (from `pval_mono`, F2) makes two premises at different fuels meet at the larger.

**F5 and D38, what fuel a recursion needs.** A generated recursion on a number recurses **structurally on the term** at one fuel level: the matcher's successor branch calls the matcher on the predecessor term, through `brecOn`, and fuel is spent only to narrow a hole (`recG`, `recL`). So the fuel a derivation needs is the number of hole narrowings along it, not the scrutinee's value: a known numeral scrutinee needs fuel 0. The brief's F5 ("fuel at least the scrutinee's value plus what the step needs") is an upper bound, not the mechanism. Proposal for D38: say that generated recursion is structural on the term and fuel-indexed only through narrowing.

**The rule's hypotheses.** `CmpF.recNat X` takes: the scrutinee complete at one fuel (`Cmp`), with a term that reads only `X ++ R`; the zero branch and the step complete with fuel over `X ++ R`, keeping supports and refining with fuel; and the step quantified over the predecessor's and the recursive result's terms. Two hypotheses are new in kind:
- `StepMono st`: the step refines with fuel and is monotone in the recursive result. It is not derived from the generated `.mono` lemmas (Fable's stop condition did not trigger: for `mixG` it follows from `recL_mono` and `recG_mono` in a few lines), but a generator would have to emit it.
- The supports of the zero branch and the step may use the environment's (`SuppEnv R τ → …`), because `add`'s zero branch is a bound variable.

**Scope (record against F5, D38).** The step introduces no fresh roots: the generated recursion takes no supply, so a step with `free` or a choice would reuse one ID across iterations. The rule fixes the roots the step may change to those outside `X ++ R`, which is sound for steps without fresh roots, the only steps the lifter produces today. A recursion whose step allocates needs a supply per iteration first.

**Pairing is per former, not up to arithmetic.** The source `Tm.add e₁ e₂` recurses on `e₁`; the target `Constraints.add p q` recurses on `p`. T2's source step was written `succ (add v1 v0)` (predecessor first) so that the two recursions correspond; with the arguments the other way round the values agree but no rule relates the two recursions. The reader (V2.4) must read `add p q` as `recNat` on `p`.

**Generated recursions reach the reference by `rfl`.** `IsRecG`/`IsRecL` (as `IsCaseG`/`IsCaseL` in N4): seven defining equations by `rfl`, and one generic transport lemma. `Constraints.add` needed one small congruence (`addG_congr`), because its generated continuation receives the fixed argument at call time; the second stop condition ("not provable by induction and `rfl`") did not trigger.

**Sorts.** No rule needed a hypothesis about types beyond what N4 used (`RootsOK`: every data root a number). N2's well-typed relation supplies nothing more for this fragment.

**`Supp` has no guard case.** A term with a guard has no support in the sense of `Supp`, so a recursion whose zero branch or step contains a guard is outside `CmpF.recNat` until V2.3 adds bind guards to `Supp` (F7).

**F6, the operational order as a rule.** It can be stated without fixing the callee's argument list: the target forms `chk` (first argument made known first) and `chkR` (second first) satisfy rules with **identical hypotheses** (`Snd.checked`/`Snd.checkedR`, `CmpF.checked`/`CmpF.checkedR`). The order is a property of the target term, invisible to observations and answers, and visible only in the search flags (`CheckedPaired.d35_order_operational`). For n arguments the rule would quantify over a permutation; nothing in the proofs depends on which permutation. This supports D35's reading (callee order operational, source rule order-free). The completeness rule is natively `CmpF`: the fuel must make both arguments known, and a hole valued `a` needs fuel `a + 1` (`known_val`), so it depends on the derivation's values.

**`known` needs no hypothesis about types.** `known_ok` (soundness) and `known_val` (completeness) hold under any coherent valuation.

**Constant folding.** With ground arguments the generated `2 − 1` is `embed 1` at every fuel; the rule-based target `chk m 2 1 monusK` reduces to the same term, so the pairing still goes through the rules (`twoMinusOne_chk` by `rfl`).

## 3. Not done yet

V2.3 (bind guards, V6, V8, T6, `sumTo` for V4), V2.4 (reader: T4, T5), and the remaining design question of the brief (mutual recursion in the reader).
