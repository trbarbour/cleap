{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. One extra solve on the suffix need not preserve its lower bound.
-- expect: UnequalTerms
-- because: 6 != 7 of type Nat
module CA39G.More where

open import Kics.Base
open import CA30R.Ledger using (from-to)
open import CA37R.Parts using (together; pay)
open import CA39G.Controls

neighbour : together (pay 9 (closed ∷ last ∷ [])) ≡ from-to 6 8
neighbour = refl

refused : together (pay 9 (closed ∷ last ∷ [])) ≡ from-to 7 8
refused = refl
