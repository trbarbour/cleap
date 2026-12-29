{-# OPTIONS --safe --cubical-compatible #-}

-- A sibling got a longer index for both. Bound to its version, the old wish leaves the five places alone. A wish that knows only its session clears them.
-- expect: UnequalTerms
-- because: 0 != 5 of type Nat
module CA33L.StaleWish where

open import Kics.Base
open import CA30K.Pool using (lookup)
open import CA33L.Controls using (by-version ; by-name)

accepted : by-version (lookup 0 0) 1 ≡ 5
accepted = refl

refused : by-name (lookup 0 0) 1 ≡ 5
refused = refl
