{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35C: the bound of the third draw is taken for the numeral that x starts from.
-- expect: UnequalTerms
-- because: != Kics.Types.Natᴸ.sucᴸ (numᴸ 1)
module CA35C.Numeral where

open import Kics.Base
open import Kics.Runtime
open import Search.Programs using (numᴸ)
open import CA34B.Sites using (bound)
open import CA35C.Chain

accepted : bound (site-x [] 2 4) ≡ numᴸ 2
accepted = refl

refused : bound (site-z [] 2 4) ≡ numᴸ 2
refused = refl
