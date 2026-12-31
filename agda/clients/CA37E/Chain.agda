{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37E, closed cases with numbers written by hand: five blocks that CA36E's verdict names, with and without a tuple in all of them.
module CA37E.Chain where

open import Kics.Base
open import CA13H.Language using (Var ; Atom ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA36E.Controls using (in-full)
open import CA36E.Quads
open import CA37E.Blocks

private variable
  A B : Set
  j n : Nat

------------------------------------------------------------------------
-- 1. Each choice of so many blocks, as one block

private
  each-of : (A → B) → List A → List B
  each-of f []       = []
  each-of f (x ∷ xs) = f x ∷ each-of f xs

two-of three-of four-of : Family (Block j) n → List (Block j)

one-of : Family (Block j) n → List (Block j)
one-of {n = zero}  _        = []
one-of {n = suc n} (as , a) = a ∷ one-of as

two-of {n = zero}  _        = []
two-of {n = suc n} (as , a) = each-of (λ b → joint b a) (one-of as) ++ two-of as

three-of {n = zero}  _        = []
three-of {n = suc n} (as , a) = each-of (λ b → joint b a) (two-of as) ++ three-of as

four-of {n = zero}  _        = []
four-of {n = suc n} (as , a) = each-of (λ b → joint b a) (three-of as) ++ four-of as

record Counts : Set where
  constructor counts
  field
    ones twos threes fours-too : List Nat

proper : Family (Block j) 5 → Counts
proper as = counts (each-of tuples (one-of as)) (each-of tuples (two-of as)) (each-of tuples (three-of as)) (each-of tuples (four-of as))

private
  times′ : Nat → Nat → List Nat
  times′ zero    v = []
  times′ (suc k) v = v ∷ times′ k v

------------------------------------------------------------------------
-- 2. The chain: x is 0, x and y agree, y and z agree, z and w agree, and w is b. If b is 0, then 0000 is in all five and 16 tuples are shown. If
-- b is 1, no tuple is in all five, and one is in none. All smaller choices share as many tuples in both.

private
  x y z w : Var 4
  x = inr (inr (inr (inl tt)))
  y = inr (inr (inl tt))
  z = inr (inl tt)
  w = inl tt

  showing : Problem 4 → Block 4
  showing = block 4 ((((tt , x) , y) , z) , w)

chain : Bool → Family (Block 4) 5
chain b = ((((tt , showing (x is false ∷ [])) , showing (x ≐ y ∷ [])) , showing (y ≐ z ∷ [])) , showing (z ≐ w ∷ [])) , showing (w is b ∷ [])

the-same-counts : (proper (chain false) ≡ counts (times′ 5 8) (times′ 10 4) (times′ 10 2) (times′ 5 1)) × (proper (chain true) ≡ counts (times′ 5 8) (times′ 10 4) (times′ 10 2) (times′ 5 1))
the-same-counts = refl , refl

-- CA36E's verdict and its lower limit are the same: 5·8 - 10·4 + 10·2 - 5·1 is 15.
the-same-verdict : (in-full (chain false) ≡ (five-share the-five [] , 15)) × (in-full (chain true) ≡ (five-share the-five [] , 15))
the-same-verdict = refl , refl

-- The union isn't. One more solve tells them apart.
other-unions : (by-table (chain false) ≡ 16) × (by-table (chain true) ≡ 15)
other-unions = refl , refl

five-together : (tuples (of-five (chain false) the-five) ≡ 1) × (tuples (of-five (chain true) the-five) ≡ 0)
five-together = refl , refl
