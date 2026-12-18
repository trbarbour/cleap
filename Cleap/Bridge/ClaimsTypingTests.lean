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

/-! ## W4: certification offered for a query that isn't typed -/

theorem hPairRes_cert : True := trivial

/--
error: logic: `Cleap.Bridge.TypingSourceTests.hPairRes` has no typing evidence `Cleap.Bridge.TypingSourceTests.hPairRes.typed` (D39: `certified` needs evidence that the program uses its typing context; `#logic_typing Cleap.Bridge.TypingSourceTests.hPairRes`: a pair-valued result: pairs are typed as scrutinees and arguments only (Q24); a pair result needs a semantics and instances for `Prod.L`)
-/
#guard_msgs in
attribute [logic_capability Cleap.Bridge.TypingSourceTests.hPairRes certified] hPairRes_cert

/-! ## W7: generation off, without and with a hand proof -/

/--
info: hOff: not typed: typing generation is off here (`set_option cleap.typing false`), and there is no hand-written `Cleap.Bridge.TypingSourceTests.hOff.typed`; not conserving: not typed
-/
#guard_msgs in
#logic_typing hOff

theorem hOff_cert : True := trivial

/--
error: logic: `Cleap.Bridge.TypingSourceTests.hOff` has no typing evidence `Cleap.Bridge.TypingSourceTests.hOff.typed` (D39: `certified` needs evidence that the program uses its typing context; `#logic_typing Cleap.Bridge.TypingSourceTests.hOff`: typing generation is off here (`set_option cleap.typing false`), and there is no hand-written `Cleap.Bridge.TypingSourceTests.hOff.typed`)
-/
#guard_msgs in
attribute [logic_capability Cleap.Bridge.TypingSourceTests.hOff certified] hOff_cert

/--
info: Cleap.Bridge.TypingSourceTests.hOff:
  certified: unsupported: logic: `Cleap.Bridge.TypingSourceTests.hOff` has no typing evidence `Cleap.Bridge.TypingSourceTests.hOff.typed` (D39: `certified` needs evidence that the program uses its typing context; `#logic_typing Cleap.Bridge.TypingSourceTests.hOff`: typing generation is off here (`set_option cleap.typing false`), and there is no hand-written `Cleap.Bridge.TypingSourceTests.hOff.typed`)
  covered: unsupported: no coverage theorem registered (a derivation for each observation gives one, `Cleap.Bridge.coversObs_of_derivation`)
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
info: Cleap.Bridge.TypingSourceTests.hHand: program Cleap.Bridge.TypingSourceTests.hHand.L; typing context: generated (Cleap.Bridge.TypingSourceTests.hHand.ctx); reading: binding
  source: Cleap.Bridge.TypingSourceTests.hHand_source; evidence: [Cleap.Bridge.TypingSourceTests.hHand_source, Cleap.Bridge.instFaithfulBitBit, Cleap.Bridge.TypingSourceTests.hHand.typed, KicsLean.answers_iff_raw_of_noData, Cleap.Bridge.TypingSourceTests.hHand_noData]; axioms: propext + Quot.sound
  certified: Cleap.Bridge.ClaimsTypingTests.hHand_cert; evidence by hand: [Cleap.Bridge.ClaimsTypingTests.hHand_cert, Cleap.Bridge.ClaimsTypingTests.hHand_good, Cleap.Bridge.TypingSourceTests.hHand.typed, Cleap.Bridge.TypingSourceTests.hHand_L]; generated: [Cleap.Bridge.Bit.L.TY.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed`; axioms: propext + Quot.sound
-/
#guard_msgs in
#logic_record hHand
/--
info: Cleap.Bridge.TypingSourceTests.hHand:
  certified: proved by Cleap.Bridge.ClaimsTypingTests.hHand_cert (registered)
  covered: unsupported: no coverage theorem registered (a derivation for each observation gives one, `Cleap.Bridge.coversObs_of_derivation`)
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
