{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38F, closed cases with numbers written by hand.
module CA38F.Controls where

open import Kics.Base
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA27F.Union using (Block ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA33D.Controls using (known-with)
open import CA36E.Controls using (five-points)
open import CA36E.Quads using (five)
open import CA37F.Anchor using (Found ; found ; shares)
open import CA37F.Controls using (chain ; all-five)
open import CA38F.Stream

private variable
  j n : Nat

q₁ q₂ q₃ q₄ q₅ : Var 5
q₅ = inl tt
q₄ = inr (inl tt)
q₃ = inr (inr (inl tt))
q₂ = inr (inr (inr (inl tt)))
q₁ = inr (inr (inr (inr (inl tt))))

-- With these pairs and triples known, and no four
from : Family (Block j) n → List (Question n) → Nat → List Nat → Book n
from as qs b sizes = evidence (each tuples as) (known-with as qs) [] b sizes

all-pairs all-triples : List (Question 5)
all-pairs = pair q₁ q₂ ∷ pair q₁ q₃ ∷ pair q₁ q₄ ∷ pair q₁ q₅ ∷ pair q₂ q₃ ∷ pair q₂ q₄ ∷ pair q₂ q₅ ∷ pair q₃ q₄ ∷ pair q₃ q₅ ∷ pair q₄ q₅ ∷ []
all-triples = triple q₁ q₂ q₃ ∷ triple q₁ q₂ q₄ ∷ triple q₁ q₂ q₅ ∷ triple q₁ q₃ q₄ ∷ triple q₁ q₃ q₅ ∷ triple q₁ q₄ q₅ ∷ triple q₂ q₃ q₄ ∷ triple q₂ q₃ q₅ ∷ triple q₂ q₄ q₅ ∷ triple q₃ q₄ q₅ ∷ []

everybody : List (Var 5)
everybody = q₅ ∷ q₄ ∷ q₃ ∷ q₂ ∷ q₁ ∷ []

------------------------------------------------------------------------
-- 1. One tuple five times. Each of the ten anchors finds the same five, and the book has one entry.

one-tuple : from five-points (all-pairs ++ all-triples) 100 (2 ∷ []) ≡ (everybody , 1) ∷ []
one-tuple = refl

-- Members in two orders
one-key : certificate (found (five q₁ q₂ q₃ q₄ q₅) 0) ≡ certificate (found (five q₃ q₅ q₁ q₄ q₂) 0)
one-key = refl

-- A better number for the same five, and then a worse one
greatest : collect (found (five q₁ q₂ q₃ q₄ q₅) 0 ∷ found (five q₃ q₅ q₁ q₄ q₂) 2 ∷ found (five q₅ q₄ q₃ q₂ q₁) 1 ∷ []) [] ≡ (everybody , 3) ∷ []
greatest = refl

------------------------------------------------------------------------
-- 2. Nothing known, nothing looked at, and equality

no-numbers : from five-points [] 100 (1 ∷ 2 ∷ []) ≡ []
no-numbers = refl

no-budget : from five-points (all-pairs ++ all-triples) 0 (2 ∷ []) ≡ []
no-budget = refl

-- CA37F's chain: the five share a tuple, and the excess is 0 for each anchor. So an empty book doesn't say that nothing is shared.
not-seen : (from (chain false) (all-pairs ++ all-triples) 100 (1 ∷ 2 ∷ []) ≡ []) × (all-five (chain false) ≡ 1)
not-seen = refl , refl

------------------------------------------------------------------------
-- 3. With one triple unknown, the three anchors that read it say nothing. The seven others find the five.

private
  but-the-first : List (Question 5) → List (Question 5)
  but-the-first []       = []
  but-the-first (_ ∷ qs) = qs

one-unknown : from five-points (all-pairs ++ but-the-first all-triples) 100 (2 ∷ []) ≡ (everybody , 1) ∷ []
one-unknown = refl
