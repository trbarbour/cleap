import Cleap.Bridge.Capability
import Cleap.Bridge.Paired

/-!
# Cleap.Bridge.TypingSourceTests: where typing evidence comes from (step P2.3, H5, H6)

doc/TASK-P2.md O6. `cleap.typing` is a generation switch: turned off, the generator supplies no
evidence, and the query is untyped and loses `source`, unless a hand proof of the fixed
statement `q.typed` is supplied, which is checked (here and where `source` is registered) and is
evidence like any other. `#logic_typing` and the refusal of `source` keep apart:

* **generation off**, no hand proof (`hOff`);
* **a hand proof** of the fixed statement (`hHand`): the only one of the three with `source`,
  the hand proof in its evidence;
* **an unsupported shape**, with the generator on (`hPairRes`, a pair-valued result: Q24's third
  capability, not this step's);
* and a declaration `q.typed` of **another statement** (`hWrong`), which is not evidence.

H6's other half, a nested pair outside the table, is `e5n` in `PairTypingTests.lean`.
-/

namespace Cleap.Bridge.TypingSourceTests

open Lean Meta Cleap.Meta KicsLean Cleap.Bridge
open Cleap.Source (Obs Val)

/-! ## Generation off, no hand proof -/

set_option cleap.typing false in
/-- The first field of `(zero, failed)`, with the generator off. -/
@[logic] def hOff : Bit := match (Bit.zero, (failed : Bit)) with | (a, _) => a

/--
info: hOff: not typed: typing generation is off here (`set_option cleap.typing false`), and there is no hand-written `Cleap.Bridge.TypingSourceTests.hOff.typed`; not conserving: not typed
-/
#guard_msgs in #logic_typing hOff

/--
error: logic: `Cleap.Bridge.TypingSourceTests.hOff` has no typing evidence `Cleap.Bridge.TypingSourceTests.hOff.typed` (D39: `source` needs evidence that the program uses its typing context; `#logic_typing Cleap.Bridge.TypingSourceTests.hOff`: typing generation is off here (`set_option cleap.typing false`), and there is no hand-written `Cleap.Bridge.TypingSourceTests.hOff.typed`); the raw claim is `sourceRaw`
-/
#guard_msgs in
@[logic_capability hOff source]
theorem hOff_true : True := trivial

/-! ## A hand proof of the fixed statement -/

set_option cleap.typing false in
/-- The same query, typed by hand. -/
@[logic] def hHand : Bit := match (Bit.zero, (failed : Bit)) with | (a, _) => a

theorem hHand_L (n : Nat) : hHand.L n = Bit.L.zero := by cases n <;> rfl

/-- The fixed statement, proved by hand. -/
theorem hHand.typed : ∀ n, TermTyping.Typed hHand.ctx (hHand.L n) := fun n => by
  rw [hHand_L]; exact Bit.L.TY.typed Bit.L.TY.zero

/--
info: hHand: typed by hand: hHand.typed (the fixed statement, checked; generation is off here); not conserving: not generated for a hand-written typing proof
-/
#guard_msgs in #logic_typing hHand

theorem hHand_noData : ∀ p s, hHand.ctx p ≠ some (.data s) := by noData_tac hHand.ctx hHand.ctxR

theorem hHand_sem (σ : Valuation) (n : Nat) :
    Semantics.sem σ (ofConst hHand.L n Supply.root) = .value .zero := by
  cases n <;> rfl

theorem hHand_raw (b : Bit) : Obs SourceTrees.e5m (enc b) ↔ answersRaw (ofConst hHand.L) b := by
  constructor
  · intro h
    have hb : b = .zero := enc_injective ((SourceTrees.e5m_obs _).mp h)
    subst hb
    exact ⟨0, σc .zero, σc_coherent _, hHand_sem _ 0⟩
  · rintro ⟨n, σ, _, hv⟩
    rw [hHand_sem] at hv
    cases hv
    exact (SourceTrees.e5m_obs _).mpr rfl

theorem x1_hHand : source% hHand = SourceTrees.e5m := rfl

@[logic_capability hHand source]
theorem hHand_source : SourceLevel hHand.ctx (source% hHand) Faithful.enc (ofConst hHand.L) :=
  SourceLevel.of_raw (KicsLean.answers_iff_raw_of_noData hHand_noData _) (x1_hHand ▸ hHand_raw)

/--
info: Cleap.Bridge.TypingSourceTests.hHand: program Cleap.Bridge.TypingSourceTests.hHand.L; typing context: generated (Cleap.Bridge.TypingSourceTests.hHand.ctx)
  relation proved: binding (source)
  classification (the reader's, of the query): binding
  source: Cleap.Bridge.TypingSourceTests.hHand_source; declaration: by hand; registration: by hand (an attribute); evidence: [Cleap.Bridge.TypingSourceTests.hHand_source, Cleap.Bridge.instFaithfulBitBit, Cleap.Bridge.TypingSourceTests.hHand.typed, KicsLean.answers_iff_raw_of_noData, Cleap.Bridge.TypingSourceTests.hHand_noData]; axioms: propext + Quot.sound
-/
#guard_msgs in #logic_record hHand

/-! ## A declaration `q.typed` of another statement -/

set_option cleap.typing false in
/-- The same query again. -/
@[logic] def hWrong : Bit := match (Bit.zero, (failed : Bit)) with | (a, _) => a

/-- Not the fixed statement. -/
theorem hWrong.typed : True := trivial

/--
info: hWrong: not typed: `hWrong.typed` is not the fixed statement `∀ n, TermTyping.Typed hWrong.ctx (run at fuel n)`; not conserving: not typed
-/
#guard_msgs in #logic_typing hWrong

/--
error: logic: `Cleap.Bridge.TypingSourceTests.hWrong` has no typing evidence `Cleap.Bridge.TypingSourceTests.hWrong.typed` (D39: `source` needs evidence that the program uses its typing context; `#logic_typing Cleap.Bridge.TypingSourceTests.hWrong`: `Cleap.Bridge.TypingSourceTests.hWrong.typed` is not the fixed statement); the raw claim is `sourceRaw`
-/
#guard_msgs in
@[logic_capability hWrong source]
theorem hWrong_true : True := trivial

/-! ## A pair-valued result (H6)

Until step P5 a pair result was untyped (no `Semantics` or `TermTyping` for `Prod.L`). Since the
owner's instances are imported at the root (`Cleap.Std.ProdInst`, after the generator fix of
REPORT-P5 F5), it is typed through the owner's table. It still doesn't conserve: `Prod.L` has no
`Conserves` instance, and the generator's attempt now fails quietly, as intended. -/

/-- A pair of constants, as the result. -/
@[logic] def hPairRes : Bit × Bit := (Bit.zero, Bit.one)

/--
info: hPairRes: typed: hPairRes.typed; not conserving: pair result: typed source correspondence is available directly (`SourceLevel` against typed answers); the conversion from raw answers lacks conservation (no `Conserves` instance for a pair)
-/
#guard_msgs in #logic_typing hPairRes

end Cleap.Bridge.TypingSourceTests
