{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21M: a page is not the search. With too little fuel the first payment is there, and
-- the status has to say that the search was cut.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA21M.StatusOfPage where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import CA21M.Client using (some; reply)

accepted : some 0 1 4 4 2 99 3 ≡ reply ((4 , 0) ∷ []) cut
accepted = refl

wrong : some 0 1 4 4 2 99 3 ≡ reply ((4 , 0) ∷ []) exhausted
wrong = refl
