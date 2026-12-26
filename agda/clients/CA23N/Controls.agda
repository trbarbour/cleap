{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23N, closed cases with results written by hand, and claims that leave out one part
-- of the action. Each is refuted where it fails, with a request next to it for which it holds.
module CA23N.Controls where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime
open import CA23N.Query
open import CA23N.Line
open import CA23N.Right
open import CA23N.Choice

------------------------------------------------------------------------
-- The requests

-- Two exchanged solutions and none in the middle
couple : (result 1 1 1 2 ≡ outcome ((1 , 0) ∷ (0 , 1) ∷ []) exhausted) × (exchanged (answers-of 1 1 1 2) ≡ answers-of 1 1 1 2)
couple = refl , refl

-- Symmetric, with a solution in the middle
with-middle : result 2 2 2 4 ≡ outcome ((2 , 0) ∷ (1 , 1) ∷ (0 , 2) ∷ []) exhausted
with-middle = refl

-- Asymmetric, and the exchanged request
asymmetric : (result 2 2 1 3 ≡ outcome ((2 , 0) ∷ (1 , 1) ∷ []) exhausted) × (result 2 1 2 3 ≡ outcome ((1 , 1) ∷ (0 , 2) ∷ []) exhausted)
asymmetric = refl , refl

-- The program that draws y first, on the first request
y-first : turned-result 1 1 1 2 ≡ outcome ((0 , 1) ∷ (1 , 0) ∷ []) exhausted
y-first = refl

------------------------------------------------------------------------
-- Finite fuel. The symmetry holds, but the solution in the middle is lost before the couple
-- around it. So a fair choice that exists with fuel 4 doesn't with fuel 3.

middle-lost : (result 2 2 2 3 ≡ outcome ((2 , 0) ∷ (0 , 2) ∷ []) cut) × (result 2 2 2 2 ≡ outcome [] cut)
middle-lost = refl , refl

no-fixed-left : (v : Nat × Nat) → v ∈ answers-of 2 2 2 3 → swap v ≡ v → ⊥
no-fixed-left _ (inl refl)       ()
no-fixed-left _ (inr (inl refl)) ()

-- A part of the list isn't symmetric, though the whole is.
take : Nat → List (Nat × Nat) → List (Nat × Nat)
take zero    vs       = []
take (suc n) []       = []
take (suc n) (v ∷ vs) = v ∷ take n vs

page-wrong : ((t b c m n : Nat) → take n (answers-of t c b m) ≡ exchanged (take n (answers-of t b c m))) → ⊥
page-wrong h = apart (h 1 1 1 2 1)
  where
  apart : (1 , 0) ∷ [] ≡ (0 , 1) ∷ [] → ⊥
  apart ()

------------------------------------------------------------------------
-- 1. Positions left as they are. The members are right. One answer alone doesn't notice.

literal-wrong : ((t b c m : Nat) → answers-of t c b m ≡ mapped swap (answers-of t b c m)) → ⊥
literal-wrong h = apart (h 1 1 1 2)
  where
  apart : (1 , 0) ∷ (0 , 1) ∷ [] ≡ (0 , 1) ∷ (1 , 0) ∷ [] → ⊥
  apart ()

literal-alone : answers-of 2 1 1 2 ≡ mapped swap (answers-of 2 1 1 2)
literal-alone = refl

-- 2. The returned pair left as it is

tuple-wrong : ((t b c m : Nat) → answers-of t c b m ≡ backwards (answers-of t b c m)) → ⊥
tuple-wrong h = apart (h 2 2 0 2)
  where
  apart : (0 , 2) ∷ [] ≡ (2 , 0) ∷ [] → ⊥
  apart ()

-- 3. The bounds left as they are. A symmetric request doesn't notice.

request-wrong : ((t b c m : Nat) → answers-of t b c m ≡ exchanged (answers-of t b c m)) → ⊥
request-wrong h = apart (h 2 2 1 3)
  where
  apart : (2 , 0) ∷ (1 , 1) ∷ [] ≡ (1 , 1) ∷ (0 , 2) ∷ [] → ⊥
  apart ()

-- 4. The draws exchanged, and the positions as well. That is one too many.

supply-wrong : ((t b c m : Nat) → answers (turned-result t c b m) ≡ exchanged (answers-of t b c m)) → ⊥
supply-wrong h = apart (h 1 1 1 2)
  where
  apart : (0 , 1) ∷ (1 , 0) ∷ [] ≡ (1 , 0) ∷ (0 , 1) ∷ [] → ⊥
  apart ()

------------------------------------------------------------------------
-- An API that returns the first answer

first-wrong : ((t b c m : Nat) → first (answers-of t c b m) ≡ maybe swap (first (answers-of t b c m))) → ⊥
first-wrong h = apart (h 1 1 1 2)
  where
  apart : just (1 , 0) ≡ just (0 , 1) → ⊥
  apart ()

-- With different bounds even the unordered pair depends on which draw comes first.
unordered-wrong : ((t b c m : Nat) → maybe unordered (first (answers-of t c b m)) ≡ maybe unordered (first (answers-of t b c m))) → ⊥
unordered-wrong h = apart (h 2 2 1 3)
  where
  apart : just (1 , 1) ≡ just (0 , 2) → ⊥
  apart ()

unordered-equal : maybe unordered (first (answers-of 1 1 1 2)) ≡ maybe unordered (first (answers (turned-result 1 1 1 2)))
unordered-equal = refl
