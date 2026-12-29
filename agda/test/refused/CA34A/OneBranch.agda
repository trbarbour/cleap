{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34A: "when x is 2, y isn't 2", taken to be about that branch alone. The row (2 , 1) of
-- the branch x = 1 is lost too.
-- expect: UnequalTerms
-- because: 2 , 1
module CA34A.OneBranch where

open import Kics.Base
open import Kics.Runtime hiding (run)
open import CA31A.Stock using (no)
open import CA34A.Asked
open import CA34A.Controls using (run)

accepted : run [] 2 7 1 (names-at [] 2 1 ((y-below-x 0 , no) ∷ [])) ≡ outcome [] exhausted
accepted = refl

refused : run [] 2 7 1 (names-at [] 2 1 ((y-below-x 0 , no) ∷ [])) ≡ outcome ((2 , 1) ∷ []) exhausted
refused = refl
