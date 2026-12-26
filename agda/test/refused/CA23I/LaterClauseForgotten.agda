{-# OPTIONS --safe --cubical-compatible #-}

-- Only the first clause counted. It is right if the second one says the same.
-- expect: UnequalTerms
-- because: 6 != 4 of type Nat
module CA23I.LaterClauseForgotten where

open import Kics.Base
open import CA23I.Cases
open import CA23I.Controls

accepted : at-fuel 1 [] (chosen (one-bit (x-or-y ∷ []))) ≡ at-fuel 1 [] (chosen (one-bit (x-or-y ∷ x-or-y ∷ [])))
accepted = refl

refused : at-fuel 1 [] (chosen (one-bit (x-or-y ∷ []))) ≡ at-fuel 1 [] (chosen shared)
refused = refl
