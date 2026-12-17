import Cleap.Prelude
import KicsLean.SortedGeneric

/-!
# Cleap.PreludeTyping: typing of the prelude's combinators (step N2d)

The typing walker (`cleap_typed`, `Cleap.Meta.Typing`) uses one lemma per construct of a
lifted body. This module gives the one for `Cleap.choice2` (`<|>`): a binary choice at a
branch site of the context, whose alternatives are typed, is typed.
-/

namespace Cleap

open KicsLean in
/-- **`<|>` is typed** when its site is a branch site and its alternatives are typed. -/
theorem choice2_typed {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [TermTyping α β]
    [TypedShape α β] {Γ : TypingCtx} {i : ID} {a b : Unit → α} (hi : ChoiceOK Γ i [0, 0])
    (ha : ∀ u, TermTyping.Typed Γ (a u)) (hb : ∀ u, TermTyping.Typed Γ (b u)) :
    TermTyping.Typed Γ (choice2 i a b) :=
  TypedShape.choice_typed hi fun k => by
    match k with
    | 0 => exact ha ()
    | 1 => exact hb ()
    | _ + 2 => exact TypedShape.fail_typed

/-- info: 'Cleap.choice2_typed' does not depend on any axioms -/
#guard_msgs in #print axioms choice2_typed

end Cleap
