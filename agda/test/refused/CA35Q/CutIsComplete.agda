{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35Q: the rows of a search that was cut are taken for all rows.
-- expect: UnequalTerms
-- because: != complete ((4 , 0) ∷ []) of type Reply
module CA35Q.CutIsComplete where

open import Kics.Base
open import CA35Q.Caller
open import CA35Q.Controls

accepted : user [] 2 7 0 9 ≡ complete ((4 , 0) ∷ [])
accepted = refl

refused : user [] 2 7 1 3 ≡ complete ((4 , 0) ∷ [])
refused = refl
