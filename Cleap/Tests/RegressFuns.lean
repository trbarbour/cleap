import Cleap.Tests.RegressTypes
open Cleap.Std (N)

/-!
# Cleap.Tests.RegressFuns: the X4 functions through `@[logic] def` (TASK-3y Y5)

Every function of step 3x's X4 table, written as a logic definition, with the same sanity
checks, all by kernel reduction (`rfl`): on ground arguments a lift equals `embed` of its
skeleton's value; on a `choice` argument the result is a `choice` with the same ID
(pull-tabbing); on `fail` it is `fail`; on a hole it narrows.

Changes from step 3x, all from TASK-3y: `not` and `and` keep their names (names through stubs,
Y3); function values take one supply per arrow (`foldl`'s function is
`Supply → β → Supply → α → β`, Y1); and `half` and `lex` are planned by the new rule (Y4).
-/

namespace Cleap.Tests.RegressFuns

open Cleap.Tests
open Cleap.Tests.RegressTypes (Tree Color)

deriving instance Lifted for Ordering

@[logic] def not : Bool → Bool
  | true => false
  | false => true
@[logic] def and : Bool → Bool → Bool
  | true, b => b
  | false, _ => false
@[logic] def append {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: append xs ys
@[logic] def add : N → N → N
  | .zero, y => y
  | .succ x, y => .succ (add x y)
@[logic] def half : N → N
  | .zero => .zero
  | .succ .zero => .zero
  | .succ (.succ m) => .succ (half m)
@[logic] def zip {α β : Type} : List α → List β → List (α × β)
  | x :: xs, y :: ys => (x, y) :: zip xs ys
  | _, _ => []
@[logic] def take {α : Type} : N → List α → List α
  | .zero, _ => []
  | .succ _, [] => []
  | .succ m, x :: xs => x :: take m xs
@[logic] def drop {α : Type} : N → List α → List α
  | .zero, xs => xs
  | .succ _, [] => []
  | .succ m, _ :: xs => drop m xs
@[logic] def cmpN : N → N → Ordering
  | .zero, .zero => .eq
  | .zero, .succ _ => .lt
  | .succ _, .zero => .gt
  | .succ a, .succ b => cmpN a b
@[logic] def lex : List N → List N → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => match cmpN x y with
    | .lt => .lt
    | .eq => lex xs ys
    | .gt => .gt
mutual
  @[logic] def isEven : N → Bool
    | .zero => true
    | .succ m => isOdd m
  @[logic] def isOdd : N → Bool
    | .zero => false
    | .succ m => isEven m
end
mutual
  @[logic] def size : Tree → N
    | .node _ kids => .succ (sizeList kids)
  @[logic] def sizeList : List Tree → N
    | [] => .zero
    | t :: ts => add (size t) (sizeList ts)
end
@[logic] def map {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: map f xs
@[logic] def foldl {α β : Type} (f : β → α → β) (b : β) : List α → β
  | [] => b
  | x :: xs => foldl f (f b x) xs
@[logic] def coin : N := .zero <|> .succ .zero
@[logic] def double (x : N) : N := add x x
-- A function value passed to a higher-order function (D27).
@[logic] def notAll (xs : List Bool) : List Bool := map not xs
-- Two occurrences of one choice site get different IDs (REVIEW-2B, section 10).
@[logic] def twoCoins : N := add coin coin

/-! ## Sanity checks -/

local notation "e" => Cleap.Lifted.embed

example (b : Bool) : not.L 3 (e b) = e (LogicSkel.Cleap.Tests.RegressFuns.not b) := by cases b <;> rfl
example (a b : Bool) : and.L 3 (e a) (e b) = e (LogicSkel.Cleap.Tests.RegressFuns.and a b) := by
  cases a <;> cases b <;> rfl
example : append.L 3 (e [n 1, n 2]) (e [n 3]) =
    e (LogicSkel.Cleap.Tests.RegressFuns.append [n 1, n 2] [n 3]) := rfl
example : add.L 3 (e (n 2)) (e (n 3)) = e (n 5) := rfl
example : half.L 3 (e (n 5)) = e (n 2) := rfl
example : half.L 3 (e (n 4)) = e (LogicSkel.Cleap.Tests.RegressFuns.half (n 4)) := rfl
example : zip.L 3 (e [n 0, n 1, n 2]) (e [true, false]) =
    e (LogicSkel.Cleap.Tests.RegressFuns.zip [n 0, n 1, n 2] [true, false]) := rfl
example : take.L 3 (e (n 2)) (e [true, false, true]) = e [true, false] := rfl
example : drop.L 3 (e (n 2)) (e [true, false, true]) = e [true] := rfl
example : lex.L 3 (e [n 1, n 2]) (e [n 1, n 3]) = Ordering.L.lt := rfl
example : lex.L 3 (e [n 1, n 2]) (e [n 1, n 2]) = Ordering.L.eq := rfl
example : lex.L 3 (e [n 2]) (e [n 1, n 2]) = Ordering.L.gt := rfl
example : isEven.L 3 (e (n 3)) = e false := rfl
example : isOdd.L 3 (e (n 3)) = e true := rfl
example : size.L 3 (e (Tree.node .zero [.node .zero [], .node .zero [.node .zero []]])) = e (n 4) := rfl
example : map.L 3 [] (fun _ b => not.L 3 b) (e [true, false]) = e [false, true] := rfl
example : foldl.L 3 [] (fun _ a _ b => add.L 3 a b) (e (n 0)) (e [n 1, n 2, n 3]) = e (n 6) := rfl
example : notAll.L 3 [] (e [true, false]) = e [false, true] := rfl

section
variable (i : KicsLean.ID) (y : N.L)

-- Pull-tabbing: the result is a choice with the same ID over the two lifted results.
example : (not.L 3 (choice2 i (fun _ => e true) (fun _ => e false))).choice? = some (i, [0, 0]) := rfl
example : (not.L 3 (choice2 i (fun _ => e true) (fun _ => e false))).branch 0 = e false := rfl
example : (not.L 3 (choice2 i (fun _ => e true) (fun _ => e false))).branch 1 = e true := rfl
example : (zip.L 3 (e [n 0]) (choice2 i (fun _ => .nil) (fun _ => e [true]))).branch 1 =
    e [(n 0, true)] := rfl

-- Failure propagates.
example : not.L 3 KicsLean.NonDet.fail = KicsLean.NonDet.fail := rfl
example : take.L 3 (e (n 1)) (KicsLean.NonDet.fail : List.L Bool.L) = KicsLean.NonDet.fail := rfl

-- Narrowing: a hole becomes a choice over the constructors, with their arities.
example : (add.L 1 (KicsLean.NonDet.hole i) y).choice? = some (i, [0, 1]) := rfl
example : (add.L 1 (KicsLean.NonDet.hole i) y).branch 0 = y := rfl
-- At fuel 0 the hole still expands once, into `cut` children (D3).
example : (add.L 0 (KicsLean.NonDet.hole i) y).branch 1 = KicsLean.NonDet.cut := rfl
example : (add.L 1 (KicsLean.NonDet.hole i) y).branch 1 = .succ (add.L 0 (KicsLean.NonDet.hole (.arg 0 i)) y) := rfl
end

-- Choices from the supply (D11): `coin` takes its ID from its site.
example : (coin.L 0 []).choice? = some (Cleap.Supply.idAt 0 [], [0, 0]) := rfl
example : (coin.L 0 []).branch 1 = e (n 1) := rfl
-- Call-time choice: both occurrences of `x` in `double x` are the same term. `double` takes
-- no supply: it creates no choice (D11).
example : (double.L 3 (coin.L 3 [7])).branch 0 = coin.L 3 [7] := rfl
example : (double.L 3 (coin.L 3 [7])).branch 1 = .succ (coin.L 3 [7]) := rfl
-- Two occurrences of `coin` get different IDs.
#guard answersAre (twoCoins.L 3 []) [n 0, n 1, n 1, n 2]
#guard answersAre (double.L 3 (coin.L 3 [])) [n 0, n 2]

end Cleap.Tests.RegressFuns
