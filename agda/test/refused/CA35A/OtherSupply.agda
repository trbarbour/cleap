{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35A: names that were made for another supply.
-- expect: UnequalTerms
-- because: != [] of type List (Nat × Nat)
module CA35A.OtherSupply where

open import Kics.Base
open import Kics.Runtime
open import CA35A.Controls

accepted : given (right []) (right []) ≡ given [] []
accepted = refl

refused : given [] (right []) ≡ given [] []
refused = refl
