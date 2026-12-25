{-# OPTIONS --safe --cubical-compatible #-}

-- The first (2,0) that the search by rounds gives has price 3. The engine's list has a
-- (2,0) of price 4 before it. The two are equal values and different answers, and the map
-- between the searches keeps them apart. The twin, with the right position, is accepted.
-- expect: UnequalTerms
-- because: 5 != 2
module CA11J.OtherRound where

open import Kics.Base
open import Kics.Runtime
open import CA10J.Linked
open import CA11D.Maps
open import CA11J.Controls using (draws)
open import CA11J.Engines using (reference; search-by)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsCertified
open import CA11J.RoundsControls using (cheap; before)

opaque
  unfolding more-is cheap

  place : Nat
  place = before (answers (search-by reference 5 (shape draws))) (move (to-engine draws 0 (2 answers-within 100 ∷ []) reference 5 tt) cheap)

  placed : place ≡ 5
  placed = refl

  misplaced : place ≡ 2
  misplaced = refl
