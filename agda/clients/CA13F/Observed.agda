{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13F: what CA11H's generated programs return, beside the arithmetic of Reference.
-- These are finite tests. That two programs give the same here says nothing of their
-- syntax: see Mistaken.
module CA13F.Observed where

open import Kics.Base
open import CA11H.Workload using (coin-links; change; redrawn)
open import CA13F.Look
open import CA13F.Reference
open import CA13F.Requests

change-run redrawn-run : Account
change-run  = account (programFor coin-links change)
redrawn-run = account (programFor coin-links redrawn)

------------------------------------------------------------------------
-- Rows by hand. The bounds differ, so their exchange shows, and x + 2y differs from y + 2x.

-- 4 from two ones and one two: nothing is there until both prices are paid, and with one
-- unit less than the bounds need, the only pair is there though the search is cut.
_ : change-run 4 2 1 1 ≡ ([] , false)
_ = refl
_ : change-run 4 2 1 2 ≡ ((2 , 1) ∷ [] , false)
_ = refl
_ : change-run 4 2 1 3 ≡ ((2 , 1) ∷ [] , true)
_ = refl
-- One one and two twos instead.
_ : change-run 4 1 2 3 ≡ ((0 , 2) ∷ [] , true)
_ = refl
-- Two ways, the one with more ones first.
_ : change-run 3 3 1 2 ≡ ((3 , 0) ∷ [] , false)
_ = refl
_ : change-run 3 3 1 4 ≡ ((3 , 0) ∷ (1 , 1) ∷ [] , true)
_ = refl

-- The guard finds g = 2 with y = 0, and then any x up to 2 comes back.
_ : redrawn-run 2 2 0 1 ≡ ([] , false)
_ = refl
_ : redrawn-run 2 2 0 2 ≡ ((2 , 0) ∷ [] , false)
_ = refl
_ : redrawn-run 2 2 0 3 ≡ ((2 , 0) ∷ (1 , 0) ∷ (0 , 0) ∷ [] , true)
_ = refl
_ : change-run 2 2 0 3 ≡ ((2 , 0) ∷ [] , true)
_ = refl

------------------------------------------------------------------------
-- All 1,001 requests with t + b + c + fuel at most 10

change-as-expected : first-apart exactly change-run change-seen 0 11 ≡ nothing
change-as-expected = refl
redrawn-as-expected : first-apart exactly redrawn-run redrawn-seen 0 11 ≡ nothing
redrawn-as-expected = refl
