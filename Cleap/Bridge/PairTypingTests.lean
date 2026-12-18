import Cleap.Bridge.Capability

/-!
# Cleap.Bridge.PairTypingTests: typing of pair scrutinees (step P1.3)

doc/TASK-P1.md X6, C4. The product table is declared with the lift by its owner,
`Cleap.Std.Prod` (step P2.1; until then it was text elaborated where a user module lifted
`Prod`); the generator types a match on a pair of typed fields with it, so `e1p` and
`e5` are typed and registered as `source` again (`Cleap/Bridge/Capability.lean`, C4 pins there).

* **Negative control.** A pair whose field is itself a pair is not in the table; the reason
  names the type.
* **D39 refusal.** With the generator turned off, a query has no `q.typed`, and registering
  `source` is refused with the recorded reason (the pin was on `e5` until this step).
* **A free pair root** (beyond P1.3: products as free roots are P1.5). Typed (the table's
  `Prod.L.hole_TY`), but its context is not flat, so the flat conservation is not emitted; the
  scoped one (`answers_iff_raw_scoped`) would need generated scope evidence (P1.5).
-/

namespace Cleap.Bridge.PairTypingTests

open KicsLean Cleap.Bridge

/-- info: 'Prod.L.narrow_typed' does not depend on any axioms -/
#guard_msgs in #print axioms Prod.L.narrow_typed
/-- info: 'Prod.L.hole_TY' does not depend on any axioms -/
#guard_msgs in #print axioms Prod.L.hole_TY

/-! ## The registry: `e1p` and `e5` hold `source` again, with their typing as evidence -/

/--
info: Cleap.Bridge.e1p: program Cleap.Bridge.e1p.L; typing context: generated (Cleap.Bridge.e1p.ctx); reading: binding
  source: Cleap.Bridge.e1p_source; evidence: [Cleap.Bridge.e1p_source, Cleap.Bridge.instFaithfulBitBit, Cleap.Bridge.e1p.typed, KicsLean.answers_iff_raw_of_noData, Cleap.Bridge.e1p_noData]; axioms: propext + Quot.sound
-/
#guard_msgs in #logic_record e1p

/--
info: Cleap.Bridge.e5: program Cleap.Bridge.e5.L; typing context: generated (Cleap.Bridge.e5.ctx); reading: binding
  source: Cleap.Bridge.e5_source; evidence: [Cleap.Bridge.e5_source, Cleap.Bridge.instFaithfulBitBit, Cleap.Bridge.e5.typed, KicsLean.answers_iff_raw_of_noData, Cleap.Bridge.e5_noData]; axioms: propext + Quot.sound
-/
#guard_msgs in #logic_record e5

/-! ## Negative control: a nested pair -/

/-- The first field of the first field of `((zero, failed), one)`. -/
@[logic] def e5n : Bit := match ((Bit.zero, (failed : Bit)), Bit.one) with | ((a, _), _) => a

/--
info: e5n: not typed: it calls `M1.L`, which is not typed: typing: continuation argument type `Prod.L (Prod.L Cleap.Bridge.Bit.L Cleap.Bridge.Bit.L)
  Cleap.Bridge.Bit.L` has no typing lemmas; not conserving: not typed
-/
#guard_msgs in #logic_typing e5n

/-! ## D39: `source` without typing evidence is refused -/

set_option cleap.typing false in
/-- `e5` with the generator off. -/
@[logic] def e5r : Bit := match (Bit.zero, (failed : Bit)) with | (a, _) => a

/--
info: e5r: not typed: typing generation is off here (`set_option cleap.typing false`); not conserving: not typed
-/
#guard_msgs in #logic_typing e5r

/--
error: logic: `Cleap.Bridge.PairTypingTests.e5r` has no typing evidence `Cleap.Bridge.PairTypingTests.e5r.typed` (D39: `source` needs evidence that the program uses its typing context; `#logic_typing Cleap.Bridge.PairTypingTests.e5r`: typing generation is off here (`set_option cleap.typing false`)); the raw claim is `sourceRaw`
-/
#guard_msgs in
@[logic_capability e5r source]
theorem e5r_true : True := trivial

/-! ## A free pair root -/

/-- A free pair of bits, and its first field. -/
@[logic] def firstFree : Bit := let p : Bit × Bit := free; match p with | (a, _) => a

/--
info: firstFree: typed: firstFree.typed; not conserving: the typing context is not flat (a data root of product type code)
-/
#guard_msgs in #logic_typing firstFree

end Cleap.Bridge.PairTypingTests
