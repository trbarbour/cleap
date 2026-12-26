{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21B, small histories in which the search is put away. Every page and number is
-- written by hand. `deep` has the answers 2 and 1, after 3 and 8 of its 9 transitions, and
-- `pairs` has 7 and 7, after 5 and 7 of 8 (CA20J.Controls).
module CA21B.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds
open import CA12A.Controls using (deep)
open import CA17A.Controls using (pairs)
open import CA20I.Counting using (more-counted)
open import CA21B.Paging

-- Here the tree is its own seed.
self : Tree Nat → Tree Nat
self t = t

-- Three pages: an answer, a page that finds only failures, and an answer.
three : After → After → List (Request × After)
three a b = (1 answers-within 100 , a) ∷ (1 answers-within 3 , b) ∷ (1 answers-within 100 , hold) ∷ []

seen : Maybe (Session Nat) → Request → Maybe (List Nat)
seen nothing  r = nothing
seen (just x) r = just (fst (more r x))

-- A client that saves what it asked for, and not what it got: the sum of its quotas.
summed : Nat → List Request → List (List Nat)
summed T []                             = []
summed T ((k answers-within q) ∷ rs) = fst (more (k answers-within q) (go-back self 1 deep T)) ∷ summed (T + q) rs

opaque
  unfolding more more-counted

  by-hand : from-start self 1 deep (three hold hold) ≡ (2 ∷ [] , 3) ∷ ([] , 6) ∷ (1 ∷ [] , 8) ∷ []
  by-hand = refl

  -- Put away before each page, or once.
  every-page : from-start self 1 deep (three save save) ≡ (2 ∷ [] , 3) ∷ ([] , 6) ∷ (1 ∷ [] , 8) ∷ []
  every-page = refl
  once : from-start self 1 deep (three hold save) ≡ (2 ∷ [] , 3) ∷ ([] , 6) ∷ (1 ∷ [] , 8) ∷ []
  once = refl

  -- Equal answers: the second 7 comes once, although the first is found again on the way.
  equal-answers : from-start self 1 pairs ((1 answers-within 100 , save) ∷ (1 answers-within 100 , save) ∷ (1 answers-within 100 , save) ∷ [])
                ≡ (7 ∷ [] , 5) ∷ (7 ∷ [] , 7) ∷ ([] , 8) ∷ []
  equal-answers = refl

  -- The client of quotas loses the 1: its number is past it.
  answer-lost : summed 0 (1 answers-within 100 ∷ 1 answers-within 3 ∷ 1 answers-within 100 ∷ []) ≡ (2 ∷ []) ∷ [] ∷ [] ∷ []
  answer-lost = refl

  -- 9 is the last number of this search, and 10 is none. With 7 the 1 is still to come.
  last-number : (seen (read-back self 1 deep 7) (1 answers-within 100) ≡ just (1 ∷ [])) × (seen (read-back self 1 deep 9) (1 answers-within 100) ≡ just [])
  last-number = refl , refl
  one-past : (read-back self 1 deep 10 ≡ nothing) × (one-page self 1 deep 10 (1 answers-within 100) ≡ nothing)
  one-past = refl , refl

  -- The number of another history of this search is taken, for it is one. A number alone
  -- doesn't say whose it is.
  another : one-page self 1 deep 3 (1 answers-within 100) ≡ just (1 ∷ [] , 8)
  another = refl
