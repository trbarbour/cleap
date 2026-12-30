{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35Q: "y isn't 1" with x open. There is no reply with rows, though target 7 has one with y = 2.
-- expect: UnequalTerms
-- because: unsupported != complete
module CA35Q.Weakened where

open import Kics.Base
open import CA35B.Language
open import CA35Q.Caller
open import CA35Q.Controls

accepted : user (x-equals 2 ∷ y-differs 1 ∷ []) 2 7 0 9 ≡ complete ((4 , 0) ∷ [])
accepted = refl

refused : user (y-differs 1 ∷ []) 2 7 0 9 ≡ complete ((4 , 0) ∷ [])
refused = refl
