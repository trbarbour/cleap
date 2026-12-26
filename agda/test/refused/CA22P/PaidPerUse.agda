{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22P: the sum uses the number of twos twice. It is drawn once, so six units pay for
-- four ones and two twos, and the search isn't cut.
-- expect: UnequalTerms
-- because: exhausted != cut
module CA22P.PaidPerUse where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import CA21M.Client using (reply)
open import CA22P.Client

accepted : with-fee 0 1 5 4 2 99 6 ≡ reply ((0 , 2) ∷ []) exhausted
accepted = refl

wrong : with-fee 0 1 5 4 2 99 6 ≡ reply ((0 , 2) ∷ []) cut
wrong = refl
