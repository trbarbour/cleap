import KicsLean.Rigid
import KicsLean.Search

/-!
# KicsLean.RigidTests: tests K1–K10 of the rigid lift (doc/TASK-T2.md)

Every test is a `#guard` (or an `example` for K9), so `lake build` fails if one breaks.
Answers are observed with `searchAt` at one fuel level. The helpers are local, so that
this file does not depend on `Tests.lean`.
-/

namespace KicsLean.RigidTests

open KicsLean

/-! ## Helpers -/

/-- The answers of a round as sorted naturals; `none` if one is not ground. -/
def nats (as : List (Answer N.L)) : Option (List Nat) :=
  (as.mapM (fun (a : Answer N.L) => a.value.toNat?)).map (·.mergeSort)

/-- `searchAt P n` gives exactly `expected` (as a multiset) and the flags `flags`. -/
def roundIs (P : Program N.L) (n : Nat) (expected : List Nat) (flags : Flags) : Bool :=
  let r := searchAt P n
  nats r.answers == some expected && r.flags == flags

/-- A ground pair of naturals. -/
def pairNats : Pair.L N.L N.L → Option (Nat × Nat)
  | .mk a b => do pure (← a.toNat?, ← b.toNat?)
  | _ => none

/-- The answers of a round as pairs, in the order found. -/
def pairs (r : Result (Pair.L N.L N.L)) : Option (List (Nat × Nat)) :=
  r.answers.mapM (fun a => pairNats a.value)

/-- The Peano numeral `k`. -/
def num (k : Nat) : N.L := N.L.ofNat k

/-- The constant function 1, the original of `ignore`. -/
def one (_ : Nat) : Nat := 1

/-- The head of a non-empty list, the original of `first`, with its precondition as a
proof argument (R4). -/
def headOf (xs : List Nat) (h : xs ≠ []) : Nat := xs.head h

/-- Division with its precondition `0 < b` as a proof argument (R4). -/
def divPos (a b : Nat) (_ : 0 < b) : Nat := a / b

/-! ## K1: `rigid1 Nat.succ coin` gives 1, 2, exhaustively -/

/-- K1. -/
def K1 : Program N.L := fun n s => rigid1 Nat.succ n (coin s)

#guard (List.range 4).all fun n => roundIs K1 n [1, 2] .none

/-! ## K2: `rigid2 Nat.gcd (coin, 6)`: `gcd 0 6 = 6`, `gcd 1 6 = 1` -/

/-- K2: `Nat.gcd` is well-founded; it is called, not lifted. -/
def K2 : Program N.L := fun n s => rigid2 Nat.gcd n (coin s) (num 6)

#guard (List.range 3).all fun n => roundIs K2 n [1, 6] .none

/-! ## K3: `gcd x y =:= 2` with both arguments free

At fuel 3 each hole takes the values 0, 1, 2 and the rest of the tree is `cut`. Only the
pairs with gcd 2 among those are answers, and the round is not exhaustive. -/

/-- K3: `let x := free; let y := free; guard (gcd x y =:= 2); (x, y)`. -/
def K3 : Program (Pair.L N.L N.L) := fun n s =>
  let (s₁, s') := Supply.split s
  let (s₂, s₃) := Supply.split s'
  let x : N.L := free s₁
  let y : N.L := free s₂
  ensure.L n (unify s₃ (rigid2 Nat.gcd n x y : N.L) (num 2)) (Pair.L.mk x y)

#guard
  let r := searchAt K3 3
  (pairs r).map (·.mergeSort (fun a b => a.1 < b.1 || (a.1 = b.1 && a.2 ≤ b.2))) ==
    some [(0, 2), (2, 0), (2, 2)] && r.flags == Flags.cut
-- Every answer has gcd 2, at every fuel tried.
#guard (List.range 4).all fun n =>
  ((pairs (searchAt K3 n)).getD []).all fun (a, b) => Nat.gcd a b == 2

/-! ## K4: `4 / coin` with `0 < y`: the obligation is false for 0, so that branch fails -/

/-- K4. -/
def K4 : Program N.L := fun n s => rigidDec2 divPos n (num 4) (coin s)

#guard (List.range 4).all fun n => roundIs K4 n [4] .none

/-! ## K5: strictness on `failed` -/

/-- K5: the rigid lift of `fun _ => 1` on `failed`. -/
def K5 : Program N.L := fun n _ => rigid1 one n (NonDet.fail : N.L)

/-- K5's contrast: tier 1 `ignore failed`. -/
def K5t1 : Program N.L := fun n _ => ignore.L n (NonDet.fail : N.L)

#guard (List.range 4).all fun n => roundIs K5 n [] .none
#guard (List.range 4).all fun n => roundIs K5t1 n [1] .none

/-! ## K6: strictness on a failed tail -/

/-- K6: the rigid lift of `head` (with `xs ≠ []`) on `1 :: failed`. -/
def K6 : Program N.L := fun n _ => rigidDec headOf n (List.L.cons (num 1) .fail)

/-- K6's contrast: tier 1 `first (1 :: failed)`. -/
def K6t1 : Program N.L := fun n _ => first.L n (List.L.cons (num 1) .fail)

#guard (List.range 4).all fun n => roundIs K6 n [] .none
#guard (List.range 4).all fun n => roundIs K6t1 n [1] .none

/-! ## K7: an unbound argument is enumerated -/

/-- K7: the rigid lift of `fun _ => 1` on `free`. -/
def K7 : Program N.L := fun n s => rigid1 one n (free s : N.L)

/-- K7's contrast: tier 1 `ignore free`. -/
def K7t1 : Program N.L := fun n s => ignore.L n (free s : N.L)

-- One answer per value 0, …, n - 1 of the hole, and `cut` beyond.
#guard (List.range 5).all fun n => roundIs K7 n (List.replicate n 1) Flags.cut
#guard (List.range 5).all fun n => roundIs K7t1 n [1] .none

/-! ## K8: sharing -/

/-- K8: `let x := coin; rigid2 (· + ·) x x`: both arguments are the same choice. -/
def K8 : Program N.L := fun n s =>
  let x := coin s
  rigid2 (· + ·) n x x

#guard (List.range 4).all fun n => roundIs K8 n [0, 2] .none

/-! ## K9: pull-tabbing keeps the choice and its ID -/

example (n : Nat) (i : ID) (ars : List Nat) (alts : Nat → N.L) :
    (rigid1 Nat.succ n (N.L.choice i ars alts) : N.L) =
      .choice i ars (fun j => rigid1 Nat.succ n (alts j)) := by
  cases n <;> rfl

example (s : Supply) :
    (rigid1 Nat.succ 2 (coin s) : N.L) =
      .choice s.id [0, 0] (fun j => rigid1 Nat.succ 2
        (match j with | 0 => N.L.zero | 1 => .succ .zero | _ => .fail)) := rfl

/-! ## K10: mixing tiers -/

/-- K10: tier 1 `add` on the result of the rigid `succ`: `(coin + 1) + 2`. -/
def K10 : Program N.L := fun n s => add.L n (rigid1 Nat.succ n (coin s)) (num 2)

#guard (List.range 4).all fun n => roundIs K10 n [(0 + 1) + 2, (1 + 1) + 2] .none

/-! ## Further checks -/

-- The adequacy theorem A1 on a few values: a known argument gives the plain result.
#guard (List.range 6).all fun a => (rigid1 Nat.succ 0 (num a) : N.L).toNat? == some (a + 1)
#guard (rigid2 Nat.gcd 0 (num 4) (num 6) : N.L).toNat? == some 2

-- `Nat.sub` with `b ≤ a` (R4): `3 - coin` is 3, 2; `coin - 3` fails on both branches.
#guard (List.range 3).all fun n =>
  roundIs (fun n s => rigidDec2 (fun a b (_ : b ≤ a) => a - b) n (num 3) (coin s)) n [2, 3]
    .none
#guard (List.range 3).all fun n =>
  roundIs (fun n s => rigidDec2 (fun a b (_ : b ≤ a) => a - b) n (coin s) (num 3)) n []
    .none

-- `Bool.L` arguments and results: `rigid2 (· && ·)` on a free Boolean and `true` gives
-- both values from fuel 1, exhaustively.
#guard
  let r := searchAt (fun n s => (rigid2 (· && ·) n (free s : Bool.L) Bool.L.true : Bool.L)) 1
  (r.answers.map (·.value.toBool?)) == [some false, some true] && r.flags == .none

-- Lists: the rigid `List.length` of a free list of naturals. Each spine level and each
-- element takes one fuel level, so at fuel 3 the lists are `[]`, `[h]` with `h` in 0, 1
-- (tail made known at fuel 1), and `[h, 0]` with `h` in 0, 1; the rest is `cut`.
#guard
  let r := searchAt (fun n s => (rigid1 List.length n (free s : List.L N.L) : N.L)) 3
  nats r.answers == some [0, 1, 1, 2, 2] && r.flags == Flags.cut

-- Pairs and colours: `rigid1 Prod.fst` of a free colour pair. The pair hole takes one
-- fuel level and its component holes another, so fuel 1 gives only `cut`, and fuel 2
-- gives each colour three times (once per second component), exhaustively.
#guard
  let P : Program Color.L := fun n s =>
    rigid1 (fun (p : Color × Color) => p.1) n (free s : Pair.L Color.L Color.L)
  let r₁ := searchAt P 1
  let r₂ := searchAt P 2
  r₁.answers.isEmpty && r₁.flags == Flags.cut && r₂.answers.length == 9 && r₂.flags == .none

-- `rigid3`: `coin + coin' + 1` with two coins and a constant.
#guard
  roundIs (fun n s =>
    let (s₁, s₂) := Supply.split s
    rigid3 (fun a b c => a + b + c) n (coin s₁) (coin s₂) (num 1)) 1 [1, 2, 2, 3] .none

end KicsLean.RigidTests
