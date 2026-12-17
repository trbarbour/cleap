# Task brief: step V2 (pairings for recursion, checked conditionals and `=:=` beside atoms)

16 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-63-79.md` (sections on N3 and N4, and item 4 of its sequence), `doc/reports/REPORT-N3.md`, `doc/reports/REPORT-N4.md`, and `doc/DESIGN.md` D34, D35, D37, D38, L15, L16, L23

## Goal and scope

Step N4 assembles a joint pairing from one lemma per source former in each direction (`Snd`, `Cmp`, `paired_of`). Its fragment v1 leaves out `=:=`, `recNat` and `checked`. Step N3 pairs recursion and checked conditionals by hand, against source terms the reader doesn't extract. This step joins the two: the per-former rules reach recursion, checked conditionals and `=:=`, and `source%` reads those forms.

One thing has to change first. `Cmp` relates a source term to one target term, and `paired_of` takes completeness at one fuel. A recursive definition's target is indexed by fuel, and the fuel a derivation needs grows with the value of its scrutinee. So completeness must let the fuel depend on the derivation (D38).

Parts, in stop order:

- **V2.0** Pin three regressions.
- **V2.1** Completeness with fuel that depends on the derivation.
- **V2.2** Rules for `recNat` and for `checked`.
- **V2.3** Fragment v2: `=:=` bind guards beside atoms.
- **V2.4** The reader extracts recursion and checked conditionals.

Two tasks run in parallel:

- steps N2b and N2c (N2a is merged, `doc/reports/REPORT-N2.md`) rename the raw relation, make the public `answers` the sorted one, and edit `KicsLean/Meaning.lean`, `SortedAnswers.lean`, the capability statement and the generator;
- `doc/TASK-K1.md` edits `KicsLean/BranchPrune.lean`, `BranchRounds.lean`, `BranchPar.lean`, `ParallelTasks.lean` and their tests.

You may add modules under `Cleap/Bridge/` and `Cleap/Source/`, edit `Cleap/Bridge/Extract.lean` and `ExtractTests.lean`, and add tests. Don't change the statements of `Snd`, `Cmp`, `paired_of`, `answersA` or `SourceLevelA`; add beside them. Don't edit `Cleap/Bridge/Statement.lean` or `Cleap/Meta/Capability.lean`: registration of joint pairings waits for N2 and the step after it.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Inputs

- `Cleap/Bridge/PairSound.lean`, `PairComplete.lean`, `PVal.lean`, `AtomPairedGen.lean`: the v1 rules and the eight pairings.
- `Cleap/Bridge/RecPaired.lean`, `CheckedPaired.lean`: N3's hand pairings (`sumTo_paired`, `d35_order_operational`).
- `Cleap/Source/Recursion.lean`, `Checked.lean`: `Tm.recNat`, `Tm.checked`, `Derives.recNat_iff`.
- `KicsLean/AtomGuard.lean`: `linK` reads operands by their spine.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| F1 | Completeness with fuel | A relation beside `Cmp`, here called `CmpF`, over a family `T : Nat → N.L`. For every source derivation it gives a fuel `n` and a sorted root assignment under which the derived value is below `pval` of `T n`. The fuel is chosen after the derivation. `Cmp` at one fuel, for a family that refines with fuel, gives `CmpF`. |
| F2 | Combining subterms | Two subterms may need different fuels. Take the larger and use refinement with fuel. State the monotonicity of `pval` in the term order once, and use it in every rule with two premises. |
| F3 | The top theorem | `paired_ofF`: soundness at every fuel and `CmpF` give `SourceLevelA`. `paired_of` stays, as the special case. |
| F4 | `pval` and exhaustion | `pval` reads cut and failure alike as bottom. No theorem of this step about exhaustive rounds, emptiness or refusal mentions `pval`. If a rule seems to need it there, stop and report. |
| F5 | Recursion | The rule follows `Derives.recNat_iff`: one scrutinee value, then the iteration, each step given its predecessor and its own recursive result. The target side is the generated recursive definition at fuel at least the scrutinee's value plus what the step needs. |
| F6 | Checked conditional | The source rule reads the arguments together (D35). The target rule fixes the operational order: triggering arguments in the callee's order, once, then the condition, then the rest with the same decisions. |
| F7 | `=:=` beside atoms | A bind guard joins `Supp`. Soundness and completeness use the unifier laws already proved for numbers and Booleans (`KicsLean/Equality.lean`); no other type is admitted (D10). |
| F8 | The reader | `source%` reads a structural recursion on a number with one recursive call as `recNat`, and the checked form of D35 as `Tm.checked`. Any other recursion is refused, with a message that names the form. The reader stays in the trusted base of `source` (D32); each new form gets an `ExtractTests` case compared with the hand-written term of N3. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| V1 | `Cmp` at one fuel, for a family that refines with fuel, gives `CmpF` | Required |
| V2 | `paired_ofF` (F3); the eight v1 pairings follow from it unchanged | Required |
| V3 | `Snd` and `CmpF` rules for `recNat` | Required |
| V4 | A joint pairing of a recursive query built only from the rules: `sumTo` applied to a choice of two numerals | Required |
| V5 | `Snd` and `CmpF` rules for `checked`; the two checked examples of N3 paired from the rules | Required for V2.2 |
| V6 | `Snd` and `CmpF` rules for a bind guard; one pairing with `=:=` and an atom on the same variable | Required for V2.3 |
| V7 | A recursive mutant fails: a step that reuses the recursive result of another branch of the scrutinee | Required |
| V8 | A `=:=` mutant fails: a lifter that drops the guard and keeps the atom | Required for V2.3 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| T1 | **Zero coefficient.** `let x : N := failed; atom!(0 * x = 0) &> zero`, and the same with `x` free | The first has no answer, at source and target. The second answers 0 with `x` unconstrained. Not run before this brief: if the surface drops the operand before reading it, pin what happens and report. |
| T2 | **Mixed histories.** Scrutinee `one ? two` (a choice of two numerals); the step returns a value that depends on both the predecessor and the recursive result, chosen so that every mixed pairing gives a value outside the answer set | Exactly the two unmixed answers, at source and target |
| T3 | The same scrutinee bound by `let` and used twice | The two uses agree (call-time choice) |
| T4 | `source%` on `sumTo` and on the checked examples | Equal to N3's hand-written terms |
| T5 | `source%` on a recursion with two recursive calls, and on recursion over a pair | Refused, with pinned messages |
| T6 | `x =:= succ y` beside `atom!(x ≤ 2)` | Answers exactly the pairs with `x = y + 1` and `x ≤ 2` |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] V2.0: T1–T3 pinned. V2.1: V1, V2.
- [ ] V2.2: V3–V5, V7. V2.3: V6, V8, T6. V2.4: T4, T5.
- [ ] No registered capability changes. Joint pairings stay unregistered.
- [ ] `doc/TRACE.md` gains section 41. `doc/reports/REPORT-V2.md` is added.

## Out of scope

- Registering `SourceLevelA` results as the capability `source` (after N2).
- A generator that emits the `Snd` and `CmpF` proofs for a definition.
- Recursion with several recursive calls, over other types, or non-structural.
- Bit atoms, pairs in the atom fragment, and atoms whose operands are compound terms.

## What to report back

In `doc/reports/REPORT-V2.md`: the status of each criterion and theorem; **design findings** against D34, D35, D38 and F1–F8, with evidence (this matters most). In particular: whether `CmpF` should replace `Cmp` or stay beside it; whether F6's operational order can be stated as a rule without fixing the callee's argument list; what the reader would need to cover mutual recursion; and whether any rule needed a hypothesis about sorts that N2's relation should supply. Don't edit `doc/DESIGN.md`; propose changes in the report.
