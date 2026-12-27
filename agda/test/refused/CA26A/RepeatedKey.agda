{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26A: evidence that lists a key twice is claimed to be as good as the same keys
-- listed once. It has the same keys, and costs one unit of fuel more.
-- expect: UnequalTerms
-- because: != nothing of type
module CA26A.RepeatedKey where

open import Kics.Base
open import Kics.Runtime using (ID; Decisions)
open import CA22L.Cost using (price)
open import CA26A.Right

k : ID
k = true ∷ []

fewer : (k ∷ k ∷ []) Within (k ∷ [])
fewer i (inl t , p)       = inl tt , p
fewer i (inr (inl t) , p) = inl tt , p

more : (k ∷ []) Within (k ∷ k ∷ [])
more i (inl t , p) = inl tt , p

accepted : (δ : Decisions) → price (k ∷ []) δ ≡ price (k ∷ []) δ
accepted = same-keys-price (k ∷ []) (k ∷ []) (refl , tt) (refl , tt) (λ i h → h) (λ i h → h)

wrong : (δ : Decisions) → price (k ∷ k ∷ []) δ ≡ price (k ∷ []) δ
wrong = same-keys-price (k ∷ k ∷ []) (k ∷ []) (refl , refl , tt) (refl , tt) fewer more
