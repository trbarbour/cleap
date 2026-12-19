import Cleap.Std.ProdInst

/-!
# Cleap.Tests.E7ShapeInst: the product's `TypedShape` with only `Cleap.Std.ProdInst` imported (step E7.1)

doc/TASK-E7.md M1, T1. Step E7 removed the second, identical `TypedShape (Prod.L α β)` instance from
`Cleap.Std.ProdGen`. The one instance is `Cleap.Std.ProdInst.instTypedShape`, beside `TermTyping`.
Synthesis, with this one import, finds it (`Cleap.Tests.E7Shape` imports both modules).
-/

namespace Cleap.Tests.E7ShapeInst

open KicsLean

variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [TermTyping α α']
  [NonDet β] [Normalize β] [Semantics β β'] [TermTyping β β']

/-- info: Cleap.Std.ProdInst.instTypedShape -/
#guard_msgs in
set_option pp.fullNames true in
#synth TypedShape (Prod.L α β) (α' × β')

end Cleap.Tests.E7ShapeInst
