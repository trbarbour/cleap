import Cleap.Bridge.TypingSourceTests

/-!
# Cleap.Bridge.ClaimsTypingTests: certification and the typing statement (step B3: W4, W7, M5)

doc/TASK-B3.md B3.4 (N8). Certification is stated in the generated typing context and needs the
typing evidence that `#logic_typing` reports (D39). Kept apart from `ClaimsTests`, which uses the
number type: the bit-valued queries of `TypingSourceTests` can't be imported beside it.
-/

namespace Cleap.Bridge.ClaimsTypingTests

open Lean Meta Elab Cleap.Meta KicsLean Cleap.Bridge
open Cleap.Bridge.TypingSourceTests

/-! ## W4: certification of a pair-valued query (changed by step P8)

Until step P8 the claim was refused: a pair result had no branch probes ("has no search instances
for its result type"). The product owner's `BranchTerm` (`Cleap.Std.ProdBranch`) gives it one, so
the claim is now stated and proved from goodness and the generated typing. Listed in
`doc/reports/REPORT-P8.md` (I5).

Step P10 (I2): the goodness is no longer by hand. The generator's walk proves `hPairRes.L.good`
(the scope predicate `Prod.L.SW GuardOK`, now that a pair is a result type of the walk), and the
product owner's `Cleap.Std.ProdGen.good_of_sw` turns it into the owner's goodness, through each
field type's generated `toRef_sw` and its reference type's `good_iff`. `hPairRes` takes no supply,
so it has no `good` capability of its own (as for a scalar query without a supply); the claim is
unchanged. -/

theorem hPairRes_good : ∀ n, Simulates.Good [] (hPairRes.L n) := fun n =>
  Cleap.Std.ProdGen.good_of_sw (fun h => KicsLean.Bool.L.good_iff.2 (Cleap.Bridge.Bit.L.toRef_sw h))
    (fun h => KicsLean.Bool.L.good_iff.2 (Cleap.Bridge.Bit.L.toRef_sw h)) (hPairRes.L.good n [])

theorem hPairRes_cert : Certified hPairRes.ctx (fun n _ => hPairRes.L n) :=
  Certified.of_good_typed hPairRes_good hPairRes.typed

attribute [logic_capability Cleap.Bridge.TypingSourceTests.hPairRes certified] hPairRes_cert

/-! ## W7: generation off, without and with a hand proof -/

/--
info: hOff: not typed: typing generation is off here (`set_option cleap.typing false`), and there is no hand-written `Cleap.Bridge.TypingSourceTests.hOff.typed`; not conserving: not typed
-/
#guard_msgs in
#logic_typing hOff

theorem hOff_true : True := trivial

/-! ## R4 of doc/TASK-B4.md: a proof of bare `Certified` with no typing evidence

`hOff` is the constant `zero`. Its goodness and a typing proof are given here by hand, under names
that are not `hOff.typed`, so the typing source still reports none: the claim registers as the bare
statement, and the typed capability is absent with the typing source's reason (Z10). -/

theorem hOff_L (n : Nat) : hOff.L n = Bit.L.zero := by cases n <;> rfl

theorem hOff_good (n : Nat) : Completes.Good (hOff.L n) := by
  rw [hOff_L]; constructor

theorem hOff_typedLocal : ∀ n, TermTyping.Typed hOff.ctx (hOff.L n) := fun n => by
  rw [hOff_L]; exact Bit.L.TY.typed Bit.L.TY.zero

theorem hOff_cert : Certified hOff.ctx (ofConst hOff.L) :=
  Certified.of_good_typed hOff_good hOff_typedLocal

/--
error: logic: `Cleap.Bridge.ClaimsTypingTests.hOff_true` does not state the capability `certified` of `Cleap.Bridge.TypingSourceTests.hOff`; expected
  Certified hOff.ctx fun n s => hOff.L n
the parts can't be compared: the statements have different heads: `True` in the theorem's type, `Cleap.Bridge.Certified` rebuilt here; the theorem's whole type:
  True
-/
#guard_msgs in
attribute [logic_capability Cleap.Bridge.TypingSourceTests.hOff certified] hOff_true

attribute [logic_capability Cleap.Bridge.TypingSourceTests.hOff good] hOff_good

-- With goodness and no typing evidence, certification is not derived, for the typing source's
-- reason, and is no internal error (Codex on PR 146).
/--
info: Cleap.Bridge.TypingSourceTests.hOff:
  certified: unsupported: no derivation: no typing evidence (typing generation is off here (`set_option cleap.typing false`), and there is no hand-written `Cleap.Bridge.TypingSourceTests.hOff.typed`); register a proof of `Certified` by hand
  covered: unsupported: no coverage registered at `Cleap.Bridge.defaultSchedule`, and the schedule has no registered resource growth (`Cleap.Bridge.ResourceProgress`) and no progress of its solver along a leaf (`Cleap.Bridge.LeafProgress`) (`@[logic_schedule_fact]`), which derived coverage needs: both facts, or resource growth alone for a query whose successful paths all have empty logs (Y9 of doc/TASK-B6.md); a coverage theorem registered directly needs neither, and certification needs neither
  sound: unsupported: no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)
  certified and covered: not derived: needs both claims
-/
#guard_msgs in
#logic_claims hOff

attribute [logic_capability Cleap.Bridge.TypingSourceTests.hOff certified] hOff_cert

/--
info: Cleap.Bridge.TypingSourceTests.hOff: program Cleap.Bridge.TypingSourceTests.hOff.L; typing context: generated (Cleap.Bridge.TypingSourceTests.hOff.ctx)
  relation proved: joint (certified)
  classification (the reader's, of the query): binding
  good: Cleap.Bridge.ClaimsTypingTests.hOff_good; declaration: by hand; registration: by hand (an attribute); evidence: [Cleap.Bridge.ClaimsTypingTests.hOff_good]; axioms: propext + Quot.sound
  certified: Cleap.Bridge.ClaimsTypingTests.hOff_cert; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: absent: typing generation is off here (`set_option cleap.typing false`), and there is no hand-written `Cleap.Bridge.TypingSourceTests.hOff.typed`; the registered claim is the bare statement (not typed); declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.ClaimsTypingTests.hOff_cert, Cleap.Bridge.ClaimsTypingTests.hOff_good, Cleap.Bridge.ClaimsTypingTests.hOff_typedLocal, Cleap.Bridge.ClaimsTypingTests.hOff_L]; generated: [Cleap.Bridge.Bit.L.TY.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.ClaimsTypingTests.hOff_good`, `Cleap.Bridge.ClaimsTypingTests.hOff_typedLocal`; direct premises (one application of `Cleap.Bridge.Certified.of_good_typed`): generated 0, schedule evidence 0, by hand 2; transitive: generated 1, reusable 0, by hand for the query 3 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound
  covered: not registered
  sound: not registered
-/
#guard_msgs in
#logic_record hOff

/--
info: Cleap.Bridge.TypingSourceTests.hOff:
  certified: proved by Cleap.Bridge.ClaimsTypingTests.hOff_cert (registered); typed certification: absent: typing generation is off here (`set_option cleap.typing false`), and there is no hand-written `Cleap.Bridge.TypingSourceTests.hOff.typed`; the registered claim is the bare statement (not typed)
  covered: unsupported: no coverage registered at `Cleap.Bridge.defaultSchedule`, and the schedule has no registered resource growth (`Cleap.Bridge.ResourceProgress`) and no progress of its solver along a leaf (`Cleap.Bridge.LeafProgress`) (`@[logic_schedule_fact]`), which derived coverage needs: both facts, or resource growth alone for a query whose successful paths all have empty logs (Y9 of doc/TASK-B6.md); a coverage theorem registered directly needs neither, and certification needs neither
  sound: unsupported: no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)
  certified and covered: not derived: needs both claims
-/
#guard_msgs in
#logic_claims hOff

/--
info: hHand: typed by hand: hHand.typed (the fixed statement, checked; generation is off here); not conserving: not generated for a hand-written typing proof
-/
#guard_msgs in
#logic_typing hHand

/-- `hHand` is the constant `zero` at every fuel, so good by hand. -/
theorem hHand_good (n : Nat) : Completes.Good (hHand.L n) := by
  rw [hHand_L]; constructor

theorem hHand_cert : Certified hHand.ctx (ofConst hHand.L) :=
  Certified.of_good_typed hHand_good hHand.typed

attribute [logic_capability Cleap.Bridge.TypingSourceTests.hHand certified] hHand_cert

/--
info: Cleap.Bridge.TypingSourceTests.hHand: program Cleap.Bridge.TypingSourceTests.hHand.L; typing context: generated (Cleap.Bridge.TypingSourceTests.hHand.ctx)
  relation proved: binding (source), joint (certified)
  classification (the reader's, of the query): binding
  source: Cleap.Bridge.TypingSourceTests.hHand_source; declaration: by hand; registration: by hand (an attribute); evidence: [Cleap.Bridge.TypingSourceTests.hHand_source, Cleap.Bridge.instFaithfulBitBit, Cleap.Bridge.TypingSourceTests.hHand.typed, KicsLean.answers_iff_raw_of_noData, Cleap.Bridge.TypingSourceTests.hHand_noData]; axioms: propext + Quot.sound
  certified: Cleap.Bridge.ClaimsTypingTests.hHand_cert; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.TypingSourceTests.hHand.typed`, by hand); declaration: by hand; registration: by hand (an attribute); evidence by hand: [Cleap.Bridge.ClaimsTypingTests.hHand_cert, Cleap.Bridge.ClaimsTypingTests.hHand_good, Cleap.Bridge.TypingSourceTests.hHand.typed, Cleap.Bridge.TypingSourceTests.hHand_L]; generated: [Cleap.Bridge.Bit.L.TY.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.ClaimsTypingTests.hHand_good`, `Cleap.Bridge.TypingSourceTests.hHand.typed`; direct premises (one application of `Cleap.Bridge.Certified.of_good_typed`): generated 0, schedule evidence 0, by hand 2; transitive: generated 1, reusable 0, by hand for the query 3 (estimated where no `@[logic_evidence]` states it); axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.TypingSourceTests.hHand.typed`): propext + Quot.sound
  covered: not registered
  sound: not registered
-/
#guard_msgs in
#logic_record hHand
/--
info: Cleap.Bridge.TypingSourceTests.hHand:
  certified: proved by Cleap.Bridge.ClaimsTypingTests.hHand_cert (registered); typed certification: the conjunction with typing (`Cleap.Bridge.TypingSourceTests.hHand.typed`, by hand)
  covered: unsupported: no coverage registered at `Cleap.Bridge.defaultSchedule`, and the schedule has no registered resource growth (`Cleap.Bridge.ResourceProgress`) and no progress of its solver along a leaf (`Cleap.Bridge.LeafProgress`) (`@[logic_schedule_fact]`), which derived coverage needs: both facts, or resource growth alone for a query whose successful paths all have empty logs (Y9 of doc/TASK-B6.md); a coverage theorem registered directly needs neither, and certification needs neither
  sound: unsupported: no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)
  certified and covered: not derived: needs both claims
-/
#guard_msgs in
#logic_claims hHand

/-! ## M5: the two constructions of the typing statement agree -/

/-- A declaration with a parameter: no single program, so no fixed typing statement. -/
@[logic] def m5p (a : Bit) : Bit := a

/--
info: Cleap.Bridge.e3: fixed true, from the program true, agree true
---
info: Cleap.Bridge.e1b: fixed true, from the program true, agree true
---
info: Cleap.Bridge.ClaimsTypingTests.m5p: fixed false, from the program false, agree true
-/
#guard_msgs in
run_meta do
  for q in [`Cleap.Bridge.e3, `Cleap.Bridge.e1b, `Cleap.Bridge.ClaimsTypingTests.m5p] do
    let fixed ← try some <$> fixedTypedStmt (q ++ `L) (q ++ `ctx) catch _ => pure none
    let prog ← match ← programOf q with
      | some P => some <$> typedStmtOfProgram (mkConst (q ++ `ctx)) P
      | none => pure none
    let agree ← match fixed, prog with
      | some a, some b => isDefEq a b
      | none, none => pure true
      | _, _ => pure false
    logInfo m!"{q}: fixed {fixed.isSome}, from the program {prog.isSome}, agree {agree}"

end Cleap.Bridge.ClaimsTypingTests
