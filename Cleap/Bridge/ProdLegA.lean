import Cleap.Bridge.Target

/-!
# Cleap.Bridge.ProdLegA: one leg of the product diamond (step P2.1, O3, H2)

doc/TASK-P2.md. A downstream module that uses pairs of `Bit`: it imports the owner of the
product lift through `Cleap` and derives nothing for `Prod`. Its typing lemma about a pair is
used by the join (`Cleap.Bridge.ProdDiamond`).
-/

namespace Cleap.Bridge.ProdLegA

open KicsLean Cleap.Bridge

/-- The first field of a pair of constants. -/
@[logic] def firstA : Bit := match (Bit.one, Bit.zero) with | (a, _) => a

/--
info: firstA: typed: firstA.typed; conserving: firstA.wellTyped_iff_raw
-/
#guard_msgs in #logic_typing firstA

/-- Evidence made in this leg: a pair of `Bit` constants is typed in every context, by the
owner's table instantiated at `Bit.L` here. -/
theorem pairTY (Γ : TypingCtx) : Prod.L.TY Γ (Prod.L.mk Bit.L.one Bit.L.zero) :=
  .mk (Bit.L.TY.typed .one) (Bit.L.TY.typed .zero)

end Cleap.Bridge.ProdLegA
