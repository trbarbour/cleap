{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30E, what computes, first part: an order of the members together with a forest over
-- them. A plan places one member after the other. Each step picks a member that isn't placed
-- yet, and may name one that is placed as its parent. So every plan is an order, and every
-- parent comes before its children: a member can't be forgotten or placed twice, and no edge
-- closes a cycle.
module CA30E.Plan where

open import Kics.Base
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family ; Forest ; at)

private variable
  X : Set

infixl 6 _⊹_
_⊹_ : Nat → Nat → Nat
m ⊹ zero  = m
m ⊹ suc k = suc m ⊹ k

-- m members are placed, and k aren't.
Plan : Nat → Nat → Set
Plan m zero    = ⊤
Plan m (suc k) = (Var (suc k) × Maybe (Var m)) × Plan (suc m) k

without : {k : Nat} → Family X (suc k) → Var (suc k) → Family X k
without             (xs , x) (inl _) = xs
without {k = suc k} (xs , x) (inr i) = without xs i , x

-- The members in the order of the plan, and the forest over them in CA29D's form
ordered : {m : Nat} (k : Nat) → Plan m k → Family X m → Family X k → Family X (m ⊹ k)
ordered zero    _             ps rs = ps
ordered (suc k) ((r , _) , P) ps rs = ordered k P (ps , at rs r) (without rs r)

forest : {m : Nat} (k : Nat) → Plan m k → Forest m → Forest (m ⊹ k)
forest zero    _             F = F
forest (suc k) ((_ , o) , P) F = forest k P (F , o)

in-order : {n : Nat} → Plan 0 n → Family X n → Family X (0 ⊹ n)
in-order {n = n} P xs = ordered n P tt xs

forest-of : {n : Nat} → Plan 0 n → Forest (0 ⊹ n)
forest-of {n} P = forest n P tt

------------------------------------------------------------------------
-- Where a member is: among the placed ones, or among the others

Place : Nat → Nat → Set
Place m k = Var m ⊎ Var k

-- The one that is picked, or one of the others
one-more-other : {k : Nat} → ⊤ ⊎ Var k → ⊤ ⊎ Var (suc k)
one-more-other (inl _) = inl tt
one-more-other (inr j) = inr (inr j)

part : (k : Nat) → Var (suc k) → Var (suc k) → ⊤ ⊎ Var k
part k       (inl _) (inl _) = inl tt
part k       (inl _) (inr j) = inr j
part (suc k) (inr r) (inl _) = inr (inl tt)
part (suc k) (inr r) (inr j) = one-more-other (part k r j)

placed : {m k : Nat} → ⊤ ⊎ Var k → Place (suc m) k
placed (inl _) = inl (inl tt)
placed (inr j) = inr j

moved : {m : Nat} (k : Nat) → Var (suc k) → Place m (suc k) → Place (suc m) k
moved k r (inl i) = inl (inr i)
moved k r (inr j) = placed (part k r j)

final : {m : Nat} (k : Nat) → Plan m k → Place m k → Var (m ⊹ k)
final zero    P             (inl i) = i
final (suc k) ((r , _) , P) l       = final k P (moved k r l)

-- Its number in the plan's order
position : {n : Nat} → Plan 0 n → Var n → Var (0 ⊹ n)
position {n} P i = final n P (inr i)

------------------------------------------------------------------------
-- Forests with the weight of each edge

parts : {n : Nat} → Family Nat n → Nat
parts {zero}  _        = 0
parts {suc n} (ws , w) = parts ws + w

root : {n : Nat} → Forest n → Var n → Var n
root {suc n} (F , o)      (inr i) = inr (root F i)
root {suc n} (F , nothing) (inl _) = inl tt
root {suc n} (F , just i)  (inl _) = inr (root F i)

maybe-if : {A : Set} → Bool → Maybe A → Maybe A
maybe-if true  o = o
maybe-if false o = nothing

open import Agda.Builtin.Nat using (_<_)

-- Only the edges that weigh more than t
heavier : {n : Nat} → Nat → Forest n → Family Nat n → Forest n
heavier {zero}  t _       _        = tt
heavier {suc n} t (F , o) (ws , w) = heavier t F ws , maybe-if (t < w) o
