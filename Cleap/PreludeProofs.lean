import Cleap.Prelude
import KicsLean.RigidProofs

/-!
# Cleap.PreludeProofs: laws of the prelude's combinators (TASK-3i I3)

Generated monotonicity proofs (`Cleap.Meta.Evidence`) use these for the combinators that
generated code calls from `Cleap.Prelude`.
-/

namespace Cleap

/-- A program choice `a <|> b` is monotone in both suspended operands. -/
theorem choice2_mono {α : Type} [KicsLean.NonDet α] [KicsLean.ApproxOrder α] [KicsLean.MonoTarget α]
    (i : KicsLean.ID) {a a' b b' : Unit → α}
    (ha : ∀ u, KicsLean.ApproxOrder.le (a u) (a' u)) (hb : ∀ u, KicsLean.ApproxOrder.le (b u) (b' u)) :
    KicsLean.ApproxOrder.le (choice2 i a b) (choice2 i a' b') :=
  KicsLean.MonoTarget.choice_le fun
    | 0 => ha ()
    | 1 => hb ()
    | _ + 2 => KicsLean.MonoTarget.fail_le

end Cleap
