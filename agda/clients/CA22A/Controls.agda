{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22A, small searches. `deep` has the answers 2 and 1, after 3 and 8 of its 9
-- transitions, and `pairs` has 7 and 7, after 5 and 7 of 8 (CA20J.Controls).
module CA22A.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds
open import CA12A.Controls using (deep)
open import CA17A.Controls using (pairs)
open import CA20J.Checkpoint using (having-spent; resume)
open import CA22A.Replay

-- The next answer, and whether anything is left after it.
next : Tree Nat → Nat → List Nat × Status
next t T = look (more (1 answers-within 100) (back-to 1 t T))
  where
  look : List Nat × Session Nat → List Nat × Status
  look (vs , x) = vs , state-of x

opaque
  unfolding after-transitions more

  beginning : back-to 1 deep 0 ≡ by-rounds 1 deep
  beginning = refl

  -- One transition before the 2, and after it.
  before-and-after : (next deep 2 ≡ (2 ∷ [] , cut)) × (next deep 3 ≡ (1 ∷ [] , cut))
  before-and-after = refl , refl

  -- In a gap of failures, with a round opened on the way.
  in-the-gap : next deep 6 ≡ (1 ∷ [] , cut)
  in-the-gap = refl

  equal-values : (next pairs 4 ≡ (7 ∷ [] , cut)) × (next pairs 5 ≡ (7 ∷ [] , cut)) × (next pairs 7 ≡ ([] , exhausted))
  equal-values = refl , (refl , refl)

  -- The end, and past it: the same session. CA20J's `resume` is for a number from outside.
  not-noticed : (back-to 1 deep 9 ≡ session [] []) × (back-to 1 deep 10 ≡ session [] [])
  not-noticed = refl , refl
  refused-there : resume {first = 1} {t = deep} (having-spent 10) ≡ nothing
  refused-there = refl
