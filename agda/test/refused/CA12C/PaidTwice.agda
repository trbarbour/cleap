{-# OPTIONS --safe --cubical-compatible #-}

-- A key that both parts decide is paid once. The two prices alone count it twice.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA12C.PaidTwice where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA10G.Sequence
open import CA11E.Price
open import CA12C.Support
open import CA12C.Compose
open import CA12C.Controls

p : Derivation [] (coin i >>=ᵀ λ _ → coin i) 1
p = inr refl

accepted : price [] (coin i >>=ᵀ λ _ → coin i) p + size (repeats [] (coin i) (λ _ → coin i) (to (dependent≅ [] (coin i) λ _ → coin i) p))
         ≡ split-price [] (coin i) (λ _ → coin i) (to (dependent≅ [] (coin i) λ _ → coin i) p)
accepted = refl

refused : price [] (coin i >>=ᵀ λ _ → coin i) p ≡ split-price [] (coin i) (λ _ → coin i) (to (dependent≅ [] (coin i) λ _ → coin i) p)
refused = refl
