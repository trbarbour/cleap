{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37B: the names for "y isn't 1" also leave the pair (1 , 1). Here its row stays.
-- expect: UnequalTerms
-- because: != (2 , 0) ∷ [] of type List (Nat × Nat)
module CA37B.GuardForgotten where

open import Kics.Base
open import CA35B.Language
open import CA35Q.Caller using (complete; incomplete; unsupported)
open import CA37B.Controls using (user)

accepted : user (y-differs 1 ∷ []) 2 4 0 9 ≡ complete []
accepted = refl

refused : user (y-differs 1 ∷ []) 2 4 0 9 ≡ complete ((2 , 0) ∷ [])
refused = refl
