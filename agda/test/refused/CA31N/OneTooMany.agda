{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31N: one place on the shelf, and the first summary is claimed to be there still.
-- expect: UnequalTerms
-- because: false != true
module CA31N.OneTooMany where

open import Kics.Base
open import CA31N.Controls
open import CA31N.Shelf
open For

accepted : did (limits 2 3) (two-names (limits 2 3)) ≡ (false , 5 , 1 , 2) ∷ (false , 3 , 2 , 3) ∷ (true , 0 , 2 , 3) ∷ []
accepted = refl

refused : did (limits 1 3) (two-names (limits 1 3)) ≡ (false , 5 , 1 , 2) ∷ (false , 3 , 1 , 1) ∷ (true , 0 , 1 , 1) ∷ []
refused = refl
