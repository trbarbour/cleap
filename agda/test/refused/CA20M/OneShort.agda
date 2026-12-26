{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA20M: with one unit of fuel too few the payments are the same, and the outcome isn't
-- complete.
-- expect: UnequalTerms
-- because: cut != exhausted
module CA20M.OneShort where

open import Kics.Base
open import Kics.Runtime using (exhausted)
open import CA19G.Tools using (result)
open import CA20M.Client using (with-fee)

accepted : with-fee 9 4 2 99 6 ≡ result ((4 , 2) ∷ []) exhausted
accepted = refl

wrong : with-fee 9 4 2 99 5 ≡ result ((4 , 2) ∷ []) exhausted
wrong = refl
