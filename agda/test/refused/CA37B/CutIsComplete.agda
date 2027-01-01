{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37B: the fuel is used up, and the reply is said to have all rows.
-- expect: UnequalTerms
-- because: complete ((4 , 0) ∷ []) of type CA35Q.Caller.Reply
module CA37B.CutIsComplete where

open import Kics.Base
open import CA35B.Language
open import CA35Q.Caller using (complete; incomplete; unsupported)
open import CA37B.Controls using (user)

accepted : user (y-differs 1 ∷ []) 2 7 1 3 ≡ incomplete ((4 , 0) ∷ [])
accepted = refl

refused : user (y-differs 1 ∷ []) 2 7 1 3 ≡ complete ((4 , 0) ∷ [])
refused = refl
