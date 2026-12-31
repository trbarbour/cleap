{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA36R: the four isn't paid, and only a safe lower limit is known. It isn't the number.
-- expect: UnequalTerms
-- because: 16 != 7 of type Nat
module CA36R.TooSmall where

open import Kics.Base
open import CA30R.Ledger using (Limits ; from-to)
open import CA35R.Controls using (in-a-ring)
open import CA36R.Client
open import CA36R.Controls using (from-nothing)

neighbour : limits (from-nothing in-a-ring ((10 , 1) ∷ [])) ≡ from-to 7 7
neighbour = refl

refused : limits (from-nothing in-a-ring ((10 , 0) ∷ [])) ≡ from-to 7 7
refused = refl
