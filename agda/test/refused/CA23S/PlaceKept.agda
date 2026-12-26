{-# OPTIONS --safe --cubical-compatible #-}

-- An earlier insertion moves the tuple, so its place doesn't name it.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA23S.PlaceKept where

open import Kics.Base
open import CA23S.Controls

accepted : place-in (refined 0 old) ≡ place-in old
accepted = refl

refused : place-in (refined 1 old) ≡ place-in old
refused = refl
