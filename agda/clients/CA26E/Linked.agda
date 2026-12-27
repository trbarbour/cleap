{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26E, the part that runs. CA19B's first conditions (Pairs) say for EVERY pair of
-- positions with one key that their bits are equal. Here the positions are gone through once, and each one gets at most
-- one condition: the bit that was decided for its key, or, if the key is open and was seen, a
-- link to its first position. That one is found in a list of the open keys seen so far. There is
-- no proof here.
module CA26E.Linked where

open import Kics.Base
open import Kics.Runtime using (ID ; Decisions ; decided ; sameID)
open import CA14C.Program using (Keys ; Bits ; Guards ; Term ; var ; bit ; _≐_ ; Var)
open import CA15A.Solve using (by-store)

-- The first position of each open key so far, the newest key in front
Seen : Nat → Set
Seen m = List (ID × Var m)

if-same : {m : Nat} → Bool → Var m → Maybe (Var m) → Maybe (Var m)
if-same true  x r = just x
if-same false x r = r

representative : {m : Nat} → ID → Seen m → Maybe (Var m)
representative i []             = nothing
representative i ((j , x) ∷ xs) = if-same (sameID i j) x (representative i xs)

-- What a position learns, and whether it is the first one of an open key
data Lesson (m : Nat) : Set where
  known : Bool → Lesson m
  link  : Var m → Lesson m
  new   : Lesson m

lesson : {m : Nat} → Maybe Bool → Maybe (Var m) → Lesson m
lesson (just c) r        = known c
lesson nothing  (just y) = link y
lesson nothing  nothing  = new

-- `at` finds a position of the rest in the whole row.
links  : {m : Nat} (n : Nat) → Decisions → (Var n → Var m) → Seen m → Keys n → Guards m
linksL : {m : Nat} → Lesson m → (n : Nat) → Decisions → (Var (suc n) → Var m) → Seen m → ID → Keys n → Guards m
links zero    δ at seen _        = []
links (suc n) δ at seen (i , is) = linksL (lesson (decided i δ) (representative i seen)) n δ at seen i is
linksL (known c) n δ at seen i is = (bit c ≐ var (at (inl tt))) ∷ links n δ (λ x → at (inr x)) seen is
linksL (link y)  n δ at seen i is = (var y ≐ var (at (inl tt))) ∷ links n δ (λ x → at (inr x)) seen is
linksL new       n δ at seen i is = links n δ (λ x → at (inr x)) ((i , at (inl tt)) ∷ seen) is

linked : (n : Nat) → Decisions → Keys n → Guards n
linked n δ ks = links n δ (λ x → x) [] ks

solved-by-links : (n : Nat) → Decisions → Keys n → Guards n → List (Bits n)
solved-by-links n δ ks gs = by-store n (linked n δ ks ++ gs)

------------------------------------------------------------------------
-- The price of finding representatives: how many pairs of keys are compared. A decided key asks
-- for none, since `lesson` looks at the decision first.

steps : {m : Nat} → ID → Seen m → Nat
steps i []             = 0
steps i ((j , _) ∷ xs) = suc (if-more (sameID i j) (steps i xs))
  where
  if-more : Bool → Nat → Nat
  if-more true  k = 0
  if-more false k = k

comparisons  : {m : Nat} (n : Nat) → Decisions → (Var n → Var m) → Seen m → Keys n → Nat
comparisonsL : {m : Nat} → Lesson m → (n : Nat) → Decisions → (Var (suc n) → Var m) → Seen m → ID → Keys n → Nat
comparisons zero    δ at seen _        = 0
comparisons (suc n) δ at seen (i , is) = comparisonsL (lesson (decided i δ) (representative i seen)) n δ at seen i is
comparisonsL (known c) n δ at seen i is = comparisons n δ (λ x → at (inr x)) seen is
comparisonsL (link y)  n δ at seen i is = steps i seen + comparisons n δ (λ x → at (inr x)) seen is
comparisonsL new       n δ at seen i is = steps i seen + comparisons n δ (λ x → at (inr x)) ((i , at (inl tt)) ∷ seen) is

compared : (n : Nat) → Decisions → Keys n → Nat
compared n δ ks = comparisons n δ (λ x → x) [] ks

-- Pairs compares each position with each later one.
pairs : Nat → Nat
pairs zero    = 0
pairs (suc n) = n + pairs n
