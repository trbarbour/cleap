import Cleap.Tests.Basic
open Cleap.Std (N)

/-!
# Cleap.Tests.Sharing: the sharing regressions (TASK-3y Y1; D27, "Lifting preserves sharing")

Each row of the brief's table is a logic definition, lifted, and its answers are enumerated
under call-time choice (`Cleap.Tests.answers`). `0`, `1`, `2` are the Peano numerals `n 0`, …;
`coin` is `zero <|> succ zero`; `+` is `add`.
-/

namespace Cleap.Tests.Sharing

open Cleap.Tests

@[logic] def coin : N := .zero <|> .succ .zero

@[logic] def add : N → N → N
  | .zero, y => y
  | .succ x, y => .succ (add x y)

@[logic] def map {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: map f xs

-- Y1.1
@[logic] def y1 : N := (fun x => add x x) coin
#guard answersAre (y1.L 4 []) [n 0, n 2]

-- Y1.2
@[logic] def y2 : N × N := let f := add coin; (f .zero, f .zero)
#guard answersAre (y2.L 4 []) [(n 0, n 0), (n 1, n 1)]

-- Y1.3
@[logic] def y3 : N × N := let c := coin; let f := fun x => add c x; (f .zero, f .zero)
#guard answersAre (y3.L 4 []) [(n 0, n 0), (n 1, n 1)]

-- Y1.4 (control)
@[logic] def y4 : N × N := let f := fun x => add coin x; (f .zero, f .zero)
#guard answersAre (y4.L 4 []) [(n 0, n 0), (n 0, n 1), (n 1, n 0), (n 1, n 1)]

-- Y1.5
@[logic] def y5 : N × N := (fun x => (x, x)) coin
#guard answersAre (y5.L 4 []) [(n 0, n 0), (n 1, n 1)]

-- Y1.6
@[logic] def y6 : N := (fun _ => N.succ .zero) (failed : N)
#guard answersAre (y6.L 4 []) [n 1]

-- Y1.7 and Y1.8 with `h` a logic definition.
@[logic] def h : N → N → N := fun _ => let y := coin; fun z => add y z
@[logic] def y7 : N × N := let g := h .zero; (g .zero, g .zero)
#guard answersAre (y7.L 4 []) [(n 0, n 0), (n 1, n 1)]
@[logic] def y8 : N × N := (h .zero .zero, h .zero .zero)
#guard answersAre (y8.L 4 []) [(n 0, n 0), (n 0, n 1), (n 1, n 0), (n 1, n 1)]

-- Y1.7 and Y1.8 with `h` let-bound.
@[logic] def y7l : N × N :=
  let h := fun (_ : N) => let y := coin; fun z => add y z
  let g := h .zero
  (g .zero, g .zero)
#guard answersAre (y7l.L 4 []) [(n 0, n 0), (n 1, n 1)]
@[logic] def y8l : N × N :=
  let h := fun (_ : N) => let y := coin; fun z => add y z
  (h .zero .zero, h .zero .zero)
#guard answersAre (y8l.L 4 []) [(n 0, n 0), (n 0, n 1), (n 1, n 0), (n 1, n 1)]

-- Y1.9
@[logic] def y9 : N × N := let f := (fun x => x) <|> (fun x => N.succ x); (f .zero, f .zero)
#guard answersAre (y9.L 4 []) [(n 0, n 0), (n 1, n 1)]

-- Y1.10
@[logic] def y10 : N := let f := fun (_ : N) => coin; add (f .zero) (f .zero)
#guard answersAre (y10.L 4 []) [n 0, n 1, n 1, n 2]

-- Y1.11
@[logic] def y11 : List N := map (add coin) [.zero, .zero]
#guard answersAre (y11.L 4 []) [[n 0, n 0], [n 1, n 1]]

-- Y1.12
@[logic] def y12 : List N := map (fun x => add coin x) [.zero, .zero]
#guard answersAre (y12.L 4 []) [[n 0, n 0], [n 0, n 1], [n 1, n 0], [n 1, n 1]]

end Cleap.Tests.Sharing
