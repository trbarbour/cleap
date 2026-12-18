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
* **A free pair root** (step P2.2). Typed (the table's `Prod.L.hole_TY`); its context is not
  flat, so the flat conservation does not apply, and the scoped one is emitted with scope from
  goodness (`firstFree`, and `linkedFree` whose fields a constraint links).
-/

namespace Cleap.Bridge.PairTypingTests

open KicsLean Cleap.Bridge

/-- info: 'Prod.L.narrow_typed' does not depend on any axioms -/
#guard_msgs in #print axioms Prod.L.narrow_typed
/-- info: 'Prod.L.hole_TY' does not depend on any axioms -/
#guard_msgs in #print axioms Prod.L.hole_TY

/-! ## The registry: `e1p` and `e5` hold `source` again, with their typing as evidence -/

/--
info: Cleap.Bridge.e1p: program Cleap.Bridge.e1p.L; typing context: generated (Cleap.Bridge.e1p.ctx)
  relation proved: binding (source)
  classification (the reader's, of the query): binding
  source: Cleap.Bridge.e1p_source; declaration: by hand; registration: by hand (an attribute); evidence: [Cleap.Bridge.e1p_source, Cleap.Bridge.instFaithfulBitBit, Cleap.Bridge.e1p.typed, KicsLean.answers_iff_raw_of_noData, Cleap.Bridge.e1p_noData]; axioms: propext + Quot.sound
-/
#guard_msgs in #logic_record e1p

/--
info: Cleap.Bridge.e5: program Cleap.Bridge.e5.L; typing context: generated (Cleap.Bridge.e5.ctx)
  relation proved: binding (source)
  classification (the reader's, of the query): binding
  source: Cleap.Bridge.e5_source; declaration: by hand; registration: by hand (an attribute); evidence: [Cleap.Bridge.e5_source, Cleap.Bridge.instFaithfulBitBit, Cleap.Bridge.e5.typed, KicsLean.answers_iff_raw_of_noData, Cleap.Bridge.e5_noData]; axioms: propext + Quot.sound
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
info: e5r: not typed: typing generation is off here (`set_option cleap.typing false`), and there is no hand-written `Cleap.Bridge.PairTypingTests.e5r.typed`; not conserving: not typed
-/
#guard_msgs in #logic_typing e5r

/--
error: logic: `Cleap.Bridge.PairTypingTests.e5r` has no typing evidence `Cleap.Bridge.PairTypingTests.e5r.typed` (D39: `source` needs evidence that the program uses its typing context; `#logic_typing Cleap.Bridge.PairTypingTests.e5r`: typing generation is off here (`set_option cleap.typing false`), and there is no hand-written `Cleap.Bridge.PairTypingTests.e5r.typed`); the raw claim is `sourceRaw`
-/
#guard_msgs in
@[logic_capability e5r source]
theorem e5r_true : True := trivial

/-! ## A free pair root (step P2.2: L2, L3, H4)

A free pair whose fields the query reads. Its typing context has a data root of product type
code, so the flat conservation does not apply; the scoped one does (`answers_iff_raw_scoped`).
Its scope comes from goodness (O4): the match site on the pair is proved good with the product
table's scope predicate (`Prod.L.SW`, `Prod.L.narrow_good`), the query gets `q.good`, and
`Completes.good_scoped` turns that into the scope. No direct scope proof was needed. -/

/-- A free pair of bits, and its first field. -/
@[logic] def firstFree : Bit := let p : Bit × Bit := free; match p with | (a, _) => a

/--
info: firstFree: typed: firstFree.typed; conserving: firstFree.wellTyped_iff_raw
-/
#guard_msgs in #logic_typing firstFree

/-- **L2.** Typed, scoped (from goodness), and so conserving. -/
example : (∀ n, KicsLean.TermTyping.Typed firstFree.ctx (firstFree.L n Supply.root)) ∧
    KicsLean.Capability.GoodAtEveryFuel firstFree.L ∧
    ∀ v, KicsLean.answers firstFree.ctx firstFree.L v ↔ KicsLean.answersRaw firstFree.L v :=
  ⟨firstFree.typed, firstFree.good, firstFree.wellTyped_iff_raw⟩

/-- info: 'Cleap.Bridge.PairTypingTests.firstFree.wellTyped_iff_raw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms firstFree.wellTyped_iff_raw

/-- **L3.** A free pair whose two fields a constraint links, with a scalar result: the first
field, when it equals the second. -/
@[logic] def linkedFree : Bit := let p : Bit × Bit := free; match p with | (a, b) => (a =:= b) &> a

/--
info: linkedFree: typed: linkedFree.typed; conserving: linkedFree.wellTyped_iff_raw
-/
#guard_msgs in #logic_typing linkedFree

/-- info: 'Cleap.Bridge.PairTypingTests.linkedFree.wellTyped_iff_raw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms linkedFree.wellTyped_iff_raw

/-! ## X4 (step P3): what stays refused

The product owner's order and bound (step P3) cover a pair of connected types as a scrutinee, an
argument or a continuation argument. A nested pair is still refused by each walk, naming the
type; a pair-valued result is refused, naming the specification of its observation
(`Cleap.Source.PairObs`, P3.4) as the semantics it still lacks. -/

/--
info: e5n: not bounded: it calls `M1.L`, which has no bound: alternatives: continuation argument type `Prod.L (Prod.L Cleap.Bridge.Bit.L Cleap.Bridge.Bit.L)
  Cleap.Bridge.Bit.L` has no bound lemmas
-/
#guard_msgs in #logic_alts e5n

/--
info: Cleap.Bridge.PairTypingTests.e5n.M1.L has no evidence: type `Prod.L (Prod.L Cleap.Bridge.Bit.L Cleap.Bridge.Bit.L)
  Cleap.Bridge.Bit.L` is a pair whose fields are not both connected: the product owner's order covers pairs of connected types (doc/TASK-P3.md P3.1)
-/
#guard_msgs in #logic_evidence e5n.M1.L

/-- A free pair as the result. -/
@[logic] def pairOut : Bit × Bit := let p : Bit × Bit := free; p

/--
info: pairOut: not bounded: a pair-valued result: the bound is generated for results with a meaning; a pair result has its observation specified (doc/TASK-P3.md P3.4) but no instances for `Prod.L`
-/
#guard_msgs in #logic_alts pairOut

/--
info: Cleap.Bridge.PairTypingTests.pairOut.L has no evidence: a pair-valued result: refinement is generated for results with a meaning; a pair result has its observation specified (doc/TASK-P3.md P3.4) but no instances for `Prod.L`
-/
#guard_msgs in #logic_evidence pairOut.L

end Cleap.Bridge.PairTypingTests
