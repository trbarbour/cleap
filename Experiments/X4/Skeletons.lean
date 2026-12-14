import Experiments.Meta.Tier
import Experiments.X3.Types

/-!
# X4, source 1: lifting `logic def` skeletons from their case trees (D3, D8, D27)

Each function of the brief's table is written as a `logic def` and lifted with
`attribute [logic]`. Every generated declaration is checked mechanically for structural recursion
and axioms in `Experiments.Audit`. The sanity checks below need no search and hold by kernel
reduction (`rfl`): on ground arguments a lift equals `embed` of its skeleton's value; on a
`choice` argument the result is a `choice` with the same ID (pull-tabbing); on `fail` it is
`fail`; on a hole it narrows.

Names avoid root-level functions (`not`, `and`, `compare`): see X2 and REPORT-3x on name
resolution.
-/

open Exp
open X3 (N Tree)

attribute [logic] Ordering

namespace X4
@[logic] def neg : Bool → Bool
  | true => false
  | false => true
attribute [logic] neg
@[logic] def andB : Bool → Bool → Bool
  | true, b => b
  | false, _ => false
attribute [logic] andB
@[logic] def append {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: append xs ys
attribute [logic] append
@[logic] def add : N → N → N
  | .zero, y => y
  | .succ x, y => .succ (add x y)
attribute [logic] add
@[logic] def half : N → N
  | .zero => .zero
  | .succ .zero => .zero
  | .succ (.succ n) => .succ (half n)
attribute [logic] half
@[logic] def zip {α β : Type} : List α → List β → List (α × β)
  | x :: xs, y :: ys => (x, y) :: zip xs ys
  | _, _ => []
attribute [logic] zip
@[logic] def take {α : Type} : N → List α → List α
  | .zero, _ => []
  | .succ _, [] => []
  | .succ n, x :: xs => x :: take n xs
attribute [logic] take
@[logic] def drop {α : Type} : N → List α → List α
  | .zero, xs => xs
  | .succ _, [] => []
  | .succ n, _ :: xs => drop n xs
attribute [logic] drop
@[logic] def cmpN : N → N → Ordering
  | .zero, .zero => .eq
  | .zero, .succ _ => .lt
  | .succ _, .zero => .gt
  | .succ a, .succ b => cmpN a b
attribute [logic] cmpN
@[logic] def lex : List N → List N → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => match cmpN x y with
    | .lt => .lt
    | .eq => lex xs ys
    | .gt => .gt
attribute [logic] lex
mutual
  @[logic] def isEven : N → Bool
    | .zero => true
    | .succ n => isOdd n
  @[logic] def isOdd : N → Bool
    | .zero => false
    | .succ n => isEven n
end
attribute [logic] isEven
mutual
  @[logic] def size : Tree → N
    | .node _ kids => .succ (sizeList kids)
  @[logic] def sizeList : List Tree → N
    | [] => .zero
    | t :: ts => add (size t) (sizeList ts)
end
attribute [logic] size
@[logic] def map {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: map f xs
attribute [logic] map
@[logic] def foldl {α β : Type} (f : β → α → β) (b : β) : List α → β
  | [] => b
  | x :: xs => foldl f (f b x) xs
attribute [logic] foldl
@[logic] def coin : N := .zero <|> .succ .zero
attribute [logic] coin
@[logic] def double (x : N) : N := add x x
attribute [logic] double
-- A function value passed to a higher-order function (D27).
@[logic] def negAll (xs : List Bool) : List Bool := map neg xs
attribute [logic] negAll
-- Two occurrences of one choice site get different IDs (REVIEW-2B, section 10).
@[logic] def twoCoins : N := add coin coin
attribute [logic] twoCoins

/-! ## Sanity checks -/

local notation "eN" => N.L.embed
local notation "eB" => Bool.L.embed

/-- A numeral. -/
def n : Nat → N
  | 0 => .zero
  | k + 1 => .succ (n k)

example (b : Bool) : neg.L 3 (eB b) = eB (LogicSkel.X4.neg b) := by cases b <;> rfl
example (a b : Bool) : andB.L 3 (eB a) (eB b) = eB (LogicSkel.X4.andB a b) := by
  cases a <;> cases b <;> rfl
example : append.L 3 (List.L.embed eN [n 1, n 2]) (List.L.embed eN [n 3]) =
    List.L.embed eN (LogicSkel.X4.append [n 1, n 2] [n 3]) := rfl
example : add.L 3 (eN (n 2)) (eN (n 3)) = eN (n 5) := rfl
example : half.L 3 (eN (n 5)) = eN (n 2) := rfl
example : half.L 3 (eN (n 4)) = eN (LogicSkel.X4.half (n 4)) := rfl
example : zip.L 3 (List.L.embed eN [n 0, n 1, n 2]) (List.L.embed eB [true, false]) =
    List.L.embed (Prod.L.embed eN eB) (LogicSkel.X4.zip [n 0, n 1, n 2] [true, false]) := rfl
example : take.L 3 (eN (n 2)) (List.L.embed eB [true, false, true]) =
    List.L.embed eB [true, false] := rfl
example : drop.L 3 (eN (n 2)) (List.L.embed eB [true, false, true]) = List.L.embed eB [true] := rfl
example : lex.L 3 (List.L.embed eN [n 1, n 2]) (List.L.embed eN [n 1, n 3]) = Ordering.L.lt := rfl
example : lex.L 3 (List.L.embed eN [n 1, n 2]) (List.L.embed eN [n 1, n 2]) = Ordering.L.eq := rfl
example : lex.L 3 (List.L.embed eN [n 2]) (List.L.embed eN [n 1, n 2]) = Ordering.L.gt := rfl
example : isEven.L 3 (eN (n 3)) = eB false := rfl
example : isOdd.L 3 (eN (n 3)) = eB true := rfl
example : size.L 3 (Tree.L.embed (.node .zero [.node .zero [], .node .zero [.node .zero []]])) =
    eN (n 4) := rfl
example : map.L 3 [] (fun _ b => neg.L 3 b) (List.L.embed eB [true, false]) =
    List.L.embed eB [false, true] := rfl
example : foldl.L 3 [] (fun _ a b => add.L 3 a b) (eN (n 0)) (List.L.embed eN [n 1, n 2, n 3]) =
    eN (n 6) := rfl
example : negAll.L 3 [] (List.L.embed eB [true, false]) = List.L.embed eB [false, true] := rfl

section
variable (i : ID) (y : N.L)

-- Pull-tabbing: the result is a choice with the same ID over the two lifted results.
example : (neg.L 3 (choice2 i (fun _ => eB true) (fun _ => eB false))).choice? = some (i, [0, 0]) := rfl
example : (neg.L 3 (choice2 i (fun _ => eB true) (fun _ => eB false))).branch 0 = eB false := rfl
example : (neg.L 3 (choice2 i (fun _ => eB true) (fun _ => eB false))).branch 1 = eB true := rfl
example : (zip.L 3 (List.L.embed eN [n 0]) (choice2 i (fun _ => .nil) (fun _ => List.L.embed eB [true]))).branch 1 =
    List.L.embed (Prod.L.embed eN eB) [(n 0, true)] := rfl

-- Failure propagates.
example : neg.L 3 NonDet.fail = NonDet.fail := rfl
example : take.L 3 (eN (n 1)) (NonDet.fail : List.L Bool.L) = NonDet.fail := rfl

-- Narrowing: a hole becomes a choice over the constructors, with their arities.
example : (add.L 1 (NonDet.hole i) y).choice? = some (i, [0, 1]) := rfl
example : (add.L 1 (NonDet.hole i) y).branch 0 = y := rfl
-- At fuel 0 the hole still expands once, into `cut` children (D3).
example : (add.L 0 (NonDet.hole i) y).branch 1 = NonDet.cut := rfl
example : (add.L 1 (NonDet.hole i) y).branch 1 = .succ (add.L 0 (NonDet.hole (i.child 0)) y) := rfl
end

-- Choices from the supply (D11): `coin` takes its ID from its site.
example : (coin.L 0 []).choice? = some (Supply.id (Supply.site 0 []), [0, 0]) := rfl
example : (coin.L 0 []).branch 1 = eN (n 1) := rfl
-- Call-time choice: both occurrences of `x` in `double x` are the same term. `double` takes
-- no supply: it creates no choice (D11).
example : (double.L 3 (coin.L 3 [7])).branch 0 = coin.L 3 [7] := rfl
example : (double.L 3 (coin.L 3 [7])).branch 1 = .succ (coin.L 3 [7]) := rfl
-- Two occurrences of `coin` get different IDs.
example : (twoCoins.L 3 []).choice? = some (Supply.id (Supply.site 0 (Supply.site 0 [])), [0, 0]) := rfl
example : ((twoCoins.L 3 []).branch 0).choice? = some (Supply.id (Supply.site 0 (Supply.site 1 [])), [0, 0]) := rfl

end X4
