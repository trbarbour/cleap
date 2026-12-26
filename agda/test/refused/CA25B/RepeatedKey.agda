{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25B: the price of a list is compared though the list has a key twice. It is within
-- the other one, and costs more all the same.
-- expect: UnequalTerms
-- because: != nothing of type
module CA25B.RepeatedKey where

open import Kics.Base
open import Kics.Runtime using (ID; _≤_)
open import CA22L.Cost using (price)
open import CA25B.Right

k : ID
k = true ∷ []

twice : (k ∷ k ∷ []) Within (k ∷ [])
twice i (inl t , p)       = inl tt , p
twice i (inr (inl t) , p) = inl tt , p
twice i (inr (inr ()) , p)

accepted : price (k ∷ []) [] ≤ price (k ∷ []) []
accepted = fewer-open (k ∷ []) (k ∷ []) (refl , tt) (refl , tt) (λ i h → h) []

wrong : price (k ∷ k ∷ []) [] ≤ price (k ∷ []) []
wrong = fewer-open (k ∷ k ∷ []) (k ∷ []) (refl , refl , tt) (refl , tt) twice []
