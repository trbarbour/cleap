{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36Q: the search is cut, and its rows are taken for all.
-- expect: UnequalTerms
-- because: != complete ((4 , 0) ∷ []) of type
module CA36Q.CutIsComplete where

open import Kics.Base
open import CA35B.Language
open import CA35Q.Caller using (complete)
open import CA36Q.Controls using (user)

accepted : user (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 7 1 9 ≡ complete ((4 , 0) ∷ [])
accepted = refl

refused : user (not-both 2 1 ∷ not-both 1 1 ∷ []) 2 7 1 3 ≡ complete ((4 , 0) ∷ [])
refused = refl
