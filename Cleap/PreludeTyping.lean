import Cleap.Prelude
import KicsLean.SortedGeneric
import KicsLean.AtomGuard
theorem CleapLibraryModule.Cleap.PreludeTyping.runtime : True := trivial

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

open KicsLean in
/-- Each operand of an `atom!` is typed (the walker's form of `∀ p ∈ ops, Typed S p.2`, as
`OpsGoodS` is for goodness; step S4, A4). -/
inductive OpsTyped (S : TypingCtx) : List (Int × N.L) → Prop
  | nil : OpsTyped S []
  | cons {c : Int} {a : N.L} {ops : List (Int × N.L)} :
      TermTyping.Typed S a → OpsTyped S ops → OpsTyped S ((c, a) :: ops)

open KicsLean in
theorem OpsTyped.typed {S : TypingCtx} : ∀ {ops : List (Int × N.L)}, OpsTyped S ops →
    ∀ p ∈ ops, N.L.Typed S p.2
  | _, .cons ha _, _, .head _ => ha
  | _, .cons _ hs, p, .tail _ hp => hs.typed p hp

open KicsLean in
/-- **`atom!` is typed**, in the walker's form (step S4, A4, decision T7): the lifted wrapper
`T.L.toRef (T.L.ofRef …)` of a lifted Boolean goes through `toRef_typed` and `ofRef_typed`, then
this lemma, then one typing goal per operand. -/
theorem linAtom_typed' (s : Supply) (rel : LinRel) {S : TypingCtx} {ops : List (Int × N.L)}
    (hops : OpsTyped S ops) (k : Int) : TermTyping.Typed S (linAtom s rel ops k) :=
  linAtom_typed s rel hops.typed k

/-- info: 'Cleap.choice2_typed' does not depend on any axioms -/
#guard_msgs in #print axioms choice2_typed

/-- info: 'Cleap.linAtom_typed'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms linAtom_typed'

end Cleap
