{-# OPTIONS --safe --cubical-compatible #-}

-- expect: UnequalTerms
-- because: nothing != just 1 of type Maybe Nat
module CA39D.Key where

open import Kics.Base
open import CA39D.Controls
open import CA39D.Store
open For xs

neighbour : number (find a b both) ≡ just 1
neighbour = refl

-- Same visible image, different occurrence.
refused : number (find a c both) ≡ just 1
refused = refl
