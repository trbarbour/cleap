{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34B: the registry alone, without the certificate of `upTo`. The registry has the names of
-- a function's source term and program, and not where the program puts its choices.
-- expect: GenericDocError
-- because: is called, and no certificate for it is given
module CA34B.NoCertificate where

open import Kics.Base
open import Kics.Examples using (upToᴱ; +ᴱ)
open import Link.Derive using (derive)
open import Link.Places using (TranslatesFor)
open import Translated using (upToᵗ; +ᵗ)
open import CA11H.Linked using (minusᵗ; settledᵗ)
open import CA11H.Workload using (minusᴱ; settledᴱ; coin-links; change)

accepted : TranslatesFor coin-links change
accepted = derive ((quote upToᴱ , quote upToᵗ) ∷ (quote +ᴱ , quote +ᵗ) ∷ (quote minusᴱ , quote minusᵗ) ∷ (quote settledᴱ , quote settledᵗ) ∷ []) coin-links change

refused : TranslatesFor coin-links change
refused = derive ((quote +ᴱ , quote +ᵗ) ∷ (quote minusᴱ , quote minusᵗ) ∷ (quote settledᴱ , quote settledᵗ) ∷ []) coin-links change
