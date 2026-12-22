import Cleap.Meta.Surface
import Cleap.Std.ProdCore
import Cleap.Std.Peano

/-!
# Cleap.Tests.P19Fixtures: reasons only a narrow import set reaches (step P19, T2)

Test module. doc/TASK-P19.md T2: one client per reason constructor. Three reasons need an
environment without the product owner's instances and legality (`Cleap.Std.ProdCore` alone, not
`Cleap.Std.Prod`), or a type whose lift has no type code; this module imports only that much:

* `pq`, a pair-valued query: typing finds no type code for a pair (`TypedReason.pairResult`), and
  legality declines the product (`LegalReason.declined .product`).
* `xq`, a query whose result type (`Bx N`, a derived lift with a type parameter) has no type code
  (`TypedReason.noTypeCode`).

Read by `Cleap.Bridge.P19Tests`.
-/

namespace Cleap.Tests.P19Fixtures

open Cleap Cleap.Std

/-- A pair-valued query, without the product owner's instances in scope. -/
@[logic] def pq : N × N := (N.zero, N.zero)

/-- A box with a type parameter: its lift has no type code. -/
inductive Bx (α : Type) where
  | mk : α → Bx α

deriving instance Lifted for Bx

/-- A query whose result type has no type code. -/
@[logic] def xq : Bx N := .mk N.zero

end Cleap.Tests.P19Fixtures
