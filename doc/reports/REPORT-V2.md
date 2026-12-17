# Report: step V2 (pairings for recursion, checked conditionals and `=:=` beside atoms)

17 December 2026 · brief: `doc/TASK-V2.md` · design: `doc/DESIGN.md` D34, D35, D37, D38, L15, L16, L23 · code: `Cleap/Bridge/V2Regressions.lean`, `PairCompleteF.lean`, `AtomPairedGenF.lean`, `PairRec.lean`, `PairRecGen.lean`, `PairChecked.lean`, `PairUnify.lean`, `PairUnifyGen.lean`, `CheckedOp.lean`, `CheckedOps.lean`, `ExtractRecTests.lean` (new), `Extract.lean` (reader) · trace: `doc/TRACE.md` §41

**Status: complete.** This report covers V2.0 to V2.4 (V3 to V8, T1 to T6). The vocabulary follows `doc/TYPE-TERMINOLOGY.md` (well-typed valuations, typing contexts).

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
| V4 | Done on T2's query (`mixQ_paired`) and on `sumTo` at target 2 (`sumTwo_pairedA`: the bind guard reads the recursion `add x y`). *Amended in step K2:* the case asked for, `sumTo` at a choice of two targets, was not done here; K2 adds it (`sumChoice_paired`, H12) | `PairRecGen`, `PairUnifyGen`; `Cleap/Bridge/SumChoice.lean` |
| V7 | Done | `mixQM_unpaired` |
| V5 | Done: `Snd.checked`, `CmpF.checked` and the mirror-image rules for the other operational order; `2 − 1` (exactly 1) and both orders of N3's free/failed example (empty) paired from the rules | `twoMinusOne_pairedA`, `afbf_pairedA`, `afbF_pairedA` (`PairChecked`) |
| V6 | Done: `Snd.unify`, `Snd.unifyR`, `Cmp.unify`, `CmpF.unify`, `CmpF.unifyL`, with the top theorem `paired_ofFT` (soundness under well-typed valuations); `t6` (`x =:= succ y`, then `x ≤ 2`) paired from the rules | `t6_paired` (`PairUnify`, `PairUnifyGen`) |
| T6 | Pinned: `t6` answers exactly 0 and 1 | `t6_answers`, `t6_obs`, `t6_obs_le` |
| V8 | Done: dropping the bind guard and keeping the atom answers 2, so the mutant is not paired with `t6`'s source | `t6M_unpaired` |
| T4 | Done: `source%` reads `sumTo` at target 2 as `sumToT 2`, both orders of N3's free/failed example as `afbfT`, and `2 − 1` as `twoMinusOneT`, all by `rfl`; also `add 1 1` (arguments bound by `let`) and a step adding two. *Amended in step K2:* `sumTo` and `2 − 1` were read on inlined copies, so no theorem connected the reader's term and the target of one declaration; K2's `sumChoice_paired` does (H13), and `sumTo` itself still needs a typed open source context (REPORT-K2 §2) | `t4_sumTo`, `t4_afbf`, `t4_afbF`, `t4_twoMinusOne`, `t4_addLit`, `t4_twice` (`ExtractRecTests`); `sumChoice_paired` |
| T5 | Done: two recursive calls, recursion on two numbers at once, a checked conditional over one variable, and an unregistered callee are refused, with pinned messages. *Amended in step K2:* recursion over a single pair, as specified, was not pinned (`bothQ` matches two numbers); K2 pins it (`pairRec`, refused at `@[logic]`, Y6) | `ExtractRecTests` |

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

**`Supp` has no guard case.** A term with a guard has no support in the sense of `Supp`, so a recursion whose zero branch or step contains a guard is outside `CmpF.recNat` until V2.3 adds bind guards to `Supp` (F7). *Amended in step K2:* V2.3 did not add it, though this report's F7 entry read as done; K2 adds `Supp.guard` (H11, `letGuard_paired`).

**F6, the operational order as a rule.** It can be stated without fixing the callee's argument list: the target forms `chk` (first argument made known first) and `chkR` (second first) satisfy rules with **identical hypotheses** (`Snd.checked`/`Snd.checkedR`, `CmpF.checked`/`CmpF.checkedR`). The order is a property of the target term, invisible to observations and answers, and visible only in the search flags (`CheckedPaired.d35_order_operational`). For n arguments the rule would quantify over a permutation; nothing in the proofs depends on which permutation. This supports D35's reading (callee order operational, source rule order-free). The completeness rule is natively `CmpF`: the fuel must make both arguments known, and a hole valued `a` needs fuel `a + 1` (`known_val`), so it depends on the derivation's values.

**`known` needs no hypothesis about types.** `known_ok` (soundness) and `known_val` (completeness) hold under any coherent valuation.

**Constant folding.** With ground arguments the generated `2 − 1` is `embed 1` at every fuel; the rule-based target `chk m 2 1 monusK` reduces to the same term, so the pairing still goes through the rules (`twoMinusOne_chk` by `rfl`).

**F7, the bind guard needs typing, and only at the top.** Under an arbitrary coherent valuation the bind guard's rule is false: two holes given the same junk tree unify, though neither is a number (`N.L.selfUnify_illTyped`), while the source's `=:=` needs a total number. Fable's resolution (17 December) is followed: `Snd` is unchanged, and the rule asks that one operand's ground meaning decode (`DecOK`). The top theorems `answersA_soundT` and `paired_ofFT` ask for soundness only under well-typed valuations, which `answersA` already quantifies over, so a typed hole supplies `DecOK` (`natHoles_hole`, `NatHoles.decOK`). `paired_ofF` is the special case that ignores the typing. A literal operand decodes under every valuation, so `sumTo` needs no typing (`Snd.unifyR`); `t6`, whose operands are both holes, does.

**The operands must be atom-free.** The unifier's laws are stated over `sem`, `pval` over `semA`; the two agree on terms without atom guards (`noAtom_semA`). So both operands must be `NoAtom`; the unifier itself has no holes and no atoms (`unify_holeFree`, `unify_noAtom`). Recursions keep `NoAtom` (`NoAtom.recL`), so `add x y` qualifies. An operand with an atom guard is outside the rule (Fable's stop condition; no such operand arises in the examples).

**`Supp` still has no guard case.** The bind guard's rules read the operands' supports, not the guarded term's, so a top-level guard needs none. A guard inside a let-bound term or a recursion's step still waits for a `Supp.guard` case (deferred; no example needs it).

**Fuel.** `CmpF.unifyL` takes the fuel the left operand's derivation chose; the body and the right operand are fixed terms. A query with recursions on both sides would combine the two fuels with `CmpF.mono`.

**F8, the reader.** Fable's ruling (17 December) is followed.
- *Recursion.* The lifter's pre-definition of `add` is `match x, y with | zero, y => y | succ x, y => succ (add x y)`: two discriminants, and the fixed argument of the recursive call is a pattern variable. So the reader accepts a `match` whose discriminants are the parameters, finds each alternative by applying the matcher to `zero` or `succ p` and the fixed variables and reducing, and refuses when that does not reduce (a fixed parameter is matched). The recursive parameter is a fresh variable outside the scope, and an alternative that reads it is refused: otherwise `match x with | zero => x | …` would read the top-level argument. Arguments that are not variables are bound once by `let` (D27). A parameterised definition such as `sumTo k` stays outside the fragment (`source%` reads closed declarations), so T4 reads a closed copy with the literal inlined.
- *Checked conditionals.* No callee name is trusted: an instance `CheckedOp o z s p f` proves, against the source's `Op2.eval`, that the condition and the callee compute `o`. The reader abstracts the two operands in both orders and emits `checked o x y` for the order whose instance resolves, so `subP a b` and `subQ b a` read alike (F6). `isDefEq` against a canonical monus does not work (Fable measured it). This adds a **registration duty to D35**: each tier 2 operation used under a checked conditional needs one `CheckedOp` theorem. A callee over one variable twice (`subP a a h`) is refused, a recorded limit.

**Mutual recursion in the reader (the brief's question).** It would need: the group's pre-definitions (`info.declNames`), a source former for a mutual recursor (the source has only `recNat`, one function, one result), and the same matcher analysis per member. The fixed-parameter shape above carries over. The source change is the large part; the reader's is modest.

## 3. Not done yet

Nothing in the brief. `sumTo` is paired at target 2, the target the generated query fixes; a family over every target would need a generated query per target or a parameter.
