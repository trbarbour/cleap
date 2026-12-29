{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34A: names made for the supply [], used at `right []`. There the name belongs to
-- a question about x, and the row (2 , 1) comes back.
-- expect: UnequalTerms
-- because: 2 , 1
module CA34A.WrongSupply where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import CA31A.Stock using (no)
open import CA34A.Asked
open import CA34A.Controls using (run)

accepted : run (right []) 2 7 1 (names-at (right []) 2 1 ((y-below-x 0 , no) ∷ [])) ≡ outcome [] exhausted
accepted = refl

refused : run (right []) 2 7 1 (names-at [] 2 1 ((y-below-x 0 , no) ∷ [])) ≡ outcome [] exhausted
refused = refl
