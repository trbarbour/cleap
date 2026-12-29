{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34A: the name of "when x is 2, is y 1?" taken from the initial bound 3 of x. It's another
-- question, and the row (3 , 0) stays.
-- expect: UnequalTerms
-- because: (3 , zero)
module CA34A.InitialBound where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import CA31A.Stock using (no)
open import CA34A.Asked
open import CA34A.Controls using (run)

accepted : run [] 2 5 0 (names-at [] 3 0 ((y-below-x 1 , no) ∷ [])) ≡ outcome [] exhausted
accepted = refl

refused : run [] 2 5 0 (names-at [] 3 0 ((y-below-x 2 , no) ∷ [])) ≡ outcome [] exhausted
refused = refl
