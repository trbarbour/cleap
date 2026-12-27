{-# OPTIONS --safe --cubical-compatible #-}

-- A record that is cut short loses the second number, and is said to be the search.
-- expect: UnequalTerms
-- because: [] != 6 ∷ [] of type List Nat
module CA26N.ShortRecord where

open import Kics.Base
open import Kics.Runtime
open import CA26N.Controls
open import CA26N.Scoped

accepted : from-short 2 1 five-six ≡ search 1 [] five-six
accepted = refl

refused : from-short 1 1 five-six ≡ search 1 [] five-six
refused = refl
