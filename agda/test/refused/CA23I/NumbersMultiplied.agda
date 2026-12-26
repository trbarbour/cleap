{-# OPTIONS --safe --cubical-compatible #-}

-- The numbers of the two clauses multiplied. That is right only if they have different private bits.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA23I.NumbersMultiplied where

open import Kics.Base
open import CA23I.Cases
open import CA23I.Controls
open import CA18H.Lists using (_*_)

-- The product of the two clauses' own numbers where x and z are false
alone : Nat
alone = at-fuel 1 (xz-are false false) (chosen (one-bit (x-or-y ∷ []))) * at-fuel 1 (xz-are false false) (chosen (one-bit (z-or-not-y ∷ [])))

accepted : alone ≡ at-fuel 1 (xz-are false false) (chosen apart-bits)
accepted = refl

refused : alone ≡ at-fuel 1 (xz-are false false) (chosen shared)
refused = refl
