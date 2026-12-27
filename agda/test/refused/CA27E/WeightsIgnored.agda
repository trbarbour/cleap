{-# OPTIONS --safe --cubical-compatible #-}

-- A weight that depends on a hidden name: fair bits don't give the rows their shares.
-- expect: UnequalTerms
-- because: 3 != 1 of type Nat
module CA27E.WeightsIgnored where

open import Kics.Base
open import CA27E.Controls

accepted : by-shown (extend only-a (one true) ((tt , true) , true)) ≡ by-shown (extend only-a (one true) ((tt , true) , false))
accepted = refl

refused : by-hidden (extend only-a (one true) ((tt , true) , true)) ≡ by-hidden (extend only-a (one true) ((tt , true) , false))
refused = refl
