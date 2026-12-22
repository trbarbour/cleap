import Cleap.Bridge.G12Claims

/-!
# Cleap.Bridge.G12Table: which query has which claims (step G12.4, Y6)

One representative for each of the 40 kinds of query. A kind is: public input or closed, number or pair
result, the class of private binding, with or without a guard. The kinds are read off the queries, and
the table comes from running the generators on them. The table refuses if a kind has no representative or
has two. T4 of doc/TASK-G12.md is the expected message below: a change in what a generator serves
changes it.
-/

open Cleap.Std (N)
open Cleap.Std.N
open Cleap.Source (Val)

namespace Cleap.Bridge.G12Table

set_option linter.unusedVariables false
set_option guard_msgs.diff false

@[logic] def cNNone : N :=
  N.succ N.zero

/-- An atom over no variable is a guard: `0 ≤ 1`. -/
@[logic] def cNNoneG : N :=
  Logic.atom (α := N) .le (.nil (Int.negSucc 0)) &> N.succ N.zero

@[logic] def cNFree : N :=
  let y : N := free; y

@[logic] def cNFreeG : N :=
  let y : N := free; atom!(y ≤ 3) &> y

@[logic] def cNDet : N :=
  let y : N := N.succ N.zero; y

@[logic] def cNDetG : N :=
  let y : N := N.succ N.zero; atom!(y ≤ 3) &> y

@[logic] def cNChoice : N :=
  let y : N := N.zero <|> N.succ N.zero; y

@[logic] def cNChoiceG : N :=
  let y : N := N.zero <|> N.succ N.zero; atom!(y ≤ 3) &> y

@[logic] def cNUndef : N :=
  let _y : N := failed; N.succ N.zero

@[logic] def cNUndefG : N :=
  let _y : N := failed; atom!(_y ≤ 3) &> N.succ N.zero

@[logic] def cPNone : N × N :=
  (N.zero, N.succ N.zero)

@[logic] def cPNoneG : N × N :=
  Logic.atom (α := N) .le (.nil (Int.negSucc 0)) &> (N.zero, N.succ N.zero)

@[logic] def cPFree : N × N :=
  let y : N := free; (y, y)

@[logic] def cPFreeG : N × N :=
  let y : N × N := free; atom!(y.1 ≤ y.2) &> y

@[logic] def cPDet : N × N :=
  let y : N := N.succ N.zero; (y, y)

@[logic] def cPDetG : N × N :=
  let y : N := N.succ N.zero; atom!(y ≤ 3) &> (y, y)

@[logic] def cPChoice : N × N :=
  let y : N := N.zero <|> N.succ N.zero; (y, y)

@[logic] def cPChoiceG : N × N :=
  let y : N := N.zero <|> N.succ N.zero; atom!(y ≤ 3) &> (y, y)

@[logic] def cPUndef : N × N :=
  let _y : N := failed; (_y, _y)

@[logic] def cPUndefG : N × N :=
  let _y : N := failed; atom!(_y ≤ 3) &> (_y, _y)

@[logic] def pNNone : N :=
  let x : N := free; x

@[logic] def pNNoneG : N :=
  let x : N := free; atom!(x ≤ 3) &> x

@[logic] def pNFree : N :=
  let x : N := free; let y : N := free; y

@[logic] def pNFreeG : N :=
  let x : N := free; let y : N := free; atom!(x ≤ y) &> y

@[logic] def pNDet : N :=
  let x : N := free; let y : N := N.succ x; y

@[logic] def pNDetG : N :=
  let x : N := free; let y : N := N.succ x; atom!(x ≤ 3) &> y

@[logic] def pNChoice : N :=
  let x : N := free; let y : N := N.zero <|> N.succ N.zero; y

@[logic] def pNChoiceG : N :=
  let x : N := free; let y : N := N.zero <|> N.succ N.zero; atom!(x ≤ 3) &> y

@[logic] def pNUndef : N :=
  let x : N := free; let _y : N := failed; x

@[logic] def pNUndefG : N :=
  let x : N := free; let _y : N := failed; atom!(x ≤ 3) &> x

@[logic] def pPNone : N × N :=
  let x : N := free; (x, x)

@[logic] def pPNoneG : N × N :=
  let x : N × N := free; atom!(x.1 ≤ x.2) &> x

@[logic] def pPFree : N × N :=
  let x : N := free; let y : N := free; (x, y)

@[logic] def pPFreeG : N × N :=
  let x : N × N := free; let y : N × N := free; atom!(x.1 ≤ x.2) &> y

@[logic] def pPDet : N × N :=
  let x : N := free; let y : N := N.succ x; (x, y)

@[logic] def pPDetG : N × N :=
  let x : N × N := free; let w : N := free; let y : N := N.succ w; atom!(x.1 ≤ x.2) &> (y, w)

@[logic] def pPChoice : N × N :=
  let x : N := free; let y : N := N.zero <|> N.succ N.zero; (x, y)

@[logic] def pPChoiceG : N × N :=
  let x : N × N := free; let y : N := N.zero <|> N.succ N.zero; atom!(x.1 ≤ x.2) &> (y, y)

@[logic] def pPUndef : N × N :=
  let x : N := free; let _y : N := failed; (x, x)

@[logic] def pPUndefG : N × N :=
  let x : N × N := free; let _y : N := failed; atom!(x.1 ≤ x.2) &> x

/--
info: | input | result | private bindings | guard | pairing | graph | claims | point |
|---|---|---|---|---|---|---|---|
| closed | number | none | no guard | yes | yes | yes | yes |
| closed | number | none | guard | yes | yes | yes | yes |
| closed | number | free | no guard | yes | yes | yes | yes |
| closed | number | free | guard | yes | yes | yes | yes |
| closed | number | deterministic | no guard | yes | yes | yes | yes |
| closed | number | deterministic | guard | yes | yes | yes | yes |
| closed | number | choice | no guard | yes | yes | yes | yes |
| closed | number | choice | guard | yes | yes | yes | yes |
| closed | number | always failing | no guard | yes | yes | yes | yes |
| closed | number | always failing | guard | yes | yes | yes | yes |
| closed | pair | none | no guard | yes | yes | yes | yes |
| closed | pair | none | guard | no (1) | no (1) | no (2) | no (3) |
| closed | pair | free | no guard | yes | yes | yes | yes |
| closed | pair | free | guard | yes | yes | yes | yes |
| closed | pair | deterministic | no guard | yes | yes | yes | yes |
| closed | pair | deterministic | guard | yes | yes | yes | yes |
| closed | pair | choice | no guard | yes | yes | yes | yes |
| closed | pair | choice | guard | no (4) | no (4) | no (2) | no (3) |
| closed | pair | always failing | no guard | no (5) | no (5) | no (2) | no (3) |
| closed | pair | always failing | guard | no (6) | no (6) | no (2) | no (3) |
| public | number | none | no guard | yes | yes | yes | yes |
| public | number | none | guard | yes | yes | yes | yes |
| public | number | free | no guard | yes | yes | yes | yes |
| public | number | free | guard | yes | yes | yes | yes |
| public | number | deterministic | no guard | yes | yes | yes | yes |
| public | number | deterministic | guard | yes | yes | yes | yes |
| public | number | choice | no guard | yes | yes | yes | yes |
| public | number | choice | guard | yes | yes | yes | yes |
| public | number | always failing | no guard | yes | yes | yes | yes |
| public | number | always failing | guard | yes | yes | yes | yes |
| public | pair | none | no guard | yes | yes | yes | yes |
| public | pair | none | guard | yes | yes | yes | yes |
| public | pair | free | no guard | yes | yes | yes | yes |
| public | pair | free | guard | yes | yes | yes | yes |
| public | pair | deterministic | no guard | yes | yes | yes | yes |
| public | pair | deterministic | guard | yes | yes | yes | yes |
| public | pair | choice | no guard | yes | yes | yes | yes |
| public | pair | choice | guard | yes | yes | yes | yes |
| public | pair | always failing | no guard | yes | yes | yes | yes |
| public | pair | always failing | guard | yes | yes | yes | yes |
(1) a guard over no variable has to be evaluated: the atom reads no binding of the query, and the joint route reads an atom on its bindings only
(2) sound: missing (no source theorem registered as `source`, and no soundness half); covered: missing (no completeness half); correct: missing (needs certified, sound and covered)
(3) no readable graph
(4) a pair below a choice (the choice comes before the pair)
(5) demand on something that fails: a field reads the shared binding 1, which is `failed`, so no pair is a result (a `failed` binding is read only when nothing demands it)
(6) no pair is left: the program fails before it builds a pair (`Prod.L.fail` at the root)
-/
#guard_msgs in
#logic_claims_table
  cNNone at [] (.ofNat 1);
  cNNoneG at [] (.ofNat 1);
  cNFree at [] 1;
  cNFreeG at [] 1;
  cNDet at [] (.ofNat 1);
  cNDetG at [] (.ofNat 1);
  cNChoice at [] (.ofNat 1);
  cNChoiceG at [] (.ofNat 1);
  cNUndef at [] (.ofNat 1);
  cNUndefG at [] (.ofNat 1);
  cPNone at [] (.pair (.ofNat 0) (.ofNat 1));
  cPNoneG at [] (.pair (.ofNat 0) (.ofNat 1));
  cPFree at [] (.pair (.ofNat 1) (.ofNat 1));
  cPFreeG at [] (.pair (.ofNat 1) (.ofNat 2));
  cPDet at [] (.pair (.ofNat 1) (.ofNat 1));
  cPDetG at [] (.pair (.ofNat 1) (.ofNat 1));
  cPChoice at [] (.pair (.ofNat 1) (.ofNat 1));
  cPChoiceG at [] (.pair (.ofNat 1) (.ofNat 1));
  cPUndef at [] (.pair (.ofNat 0) (.ofNat 1));
  cPUndefG at [] (.pair (.ofNat 0) (.ofNat 1));
  pNNone public x at [1] (.ofNat 1);
  pNNoneG public x at [1] (.ofNat 1);
  pNFree public x at [1] 1;
  pNFreeG public x at [1] 1;
  pNDet public x at [1] (.ofNat 2);
  pNDetG public x at [1] (.ofNat 2);
  pNChoice public x at [1] (.ofNat 1);
  pNChoiceG public x at [1] (.ofNat 1);
  pNUndef public x at [1] (.ofNat 1);
  pNUndefG public x at [1] (.ofNat 1);
  pPNone public x at [1] (.pair (.ofNat 1) (.ofNat 1));
  pPNoneG public x at [1, 2] (.pair (.ofNat 1) (.ofNat 2));
  pPFree public x at [1] (.pair (.ofNat 1) (.ofNat 1));
  pPFreeG public x at [1, 2] (.pair (.ofNat 1) (.ofNat 2));
  pPDet public x at [1] (.pair (.ofNat 1) (.ofNat 2));
  pPDetG public x w at [1, 2, 3] (.pair (.ofNat 4) (.ofNat 3));
  pPChoice public x at [1] (.pair (.ofNat 1) (.ofNat 0));
  pPChoiceG public x at [1, 2] (.pair (.ofNat 1) (.ofNat 1));
  pPUndef public x at [1] (.pair (.ofNat 1) (.ofNat 1));
  pPUndefG public x at [1, 2] (.pair (.ofNat 1) (.ofNat 2))

end Cleap.Bridge.G12Table
