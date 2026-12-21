import Cleap.Source.Semantics
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.CheckedOp: registered checked operations (step V2.4, D35, F8)

The reader (`Cleap.Bridge.Extract`) reads a checked conditional
`if h : p x y then f x y h else failed` as the source former `checked o x y` only when an
instance `CheckedOp o z s p f` says, by a kernel-checked theorem, that the condition `p` and the
callee `f` compute the source's own operation `o` (`Op2.eval`) on the Peano type with
constructors `z` and `s`. No callee name is trusted, and the callee stays opaque (tier 2). The
argument order of the callee is the instance's business: `subQ b a` is registered as
`fun a b h => subQ b a h`, so both operational orders read as one source term (F6).
-/

namespace Cleap.Bridge

open Cleap.Source (Op2)

/-- **`CheckedOp o z s p f`**: under the reading `enc` of the Peano type (`z` is 0, `s` adds one),
`p a b` holds exactly when `o` is defined at `a, b`, and then `f a b h` is its result. -/
class CheckedOp {N : Type} (o : outParam Op2) (z : N) (s : N → N) (p : N → N → Prop)
    (f : ∀ a b, p a b → N) : Prop where
  spec : ∃ enc : N → Nat, enc z = 0 ∧ (∀ x, enc (s x) = enc x + 1) ∧
    (∀ a b, p a b ↔ (o.eval (enc a) (enc b)).isSome = true) ∧
    ∀ a b (h : p a b), o.eval (enc a) (enc b) = some (enc (f a b h))

end Cleap.Bridge
