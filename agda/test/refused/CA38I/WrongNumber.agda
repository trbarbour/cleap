{-# OPTIONS --safe --cubical-compatible #-}

-- 20 is on the screen, and the user typed 19. `CA38I.Controls.with-20` has the right number.
-- expect: UnequalTerms
-- because: in-the-end 19 != 
module CA38I.WrongNumber where

open import Kics.Base
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA38I.Controls using (in-the-end)

opaque
  unfolding more-counted more-countedᶜ from-list

  no-row-twice : in-the-end 19 ≡ (0 , 1) ∷ (2 , 0) ∷ []
  no-row-twice = refl
