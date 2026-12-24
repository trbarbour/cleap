{-# OPTIONS --safe --cubical-compatible #-}

-- The positions of one value in a list, numbered. The convention, stated here
-- once: position 0 is the first occurrence from the front of the list, and other
-- values aren't counted. `_∈_` tells two occurrences of equal values apart, and so
-- do these numbers.
module Search.Positions where

open import Kics.Base
open import Kics.Bag

-- `Fin k` holds the numbers below `k`: `inl tt` is 0, and `inr` adds one.
Fin : Nat → Set
Fin zero    = ⊥
Fin (suc k) = ⊤ ⊎ Fin k

count : {A : Set} → Discrete A → A → List A → Nat
count _≟_ v []       = zero
count _≟_ v (w ∷ ws) with w ≟ v
... | yes _ = suc (count _≟_ v ws)
... | no  _ = count _≟_ v ws

positions : {A : Set} (_≟_ : Discrete A) (v : A) (ws : List A) → Fin (count _≟_ v ws) ≅ v ∈ ws
positions _≟_ v []       = id≅
positions _≟_ v (w ∷ ws) with w ≟ v
... | yes e = first ⊎≅ positions _≟_ v ws
  where
  first : ⊤ ≅ (w ≡ v)
  first = iso (λ _ → e) (λ _ → tt) (λ _ → refl) (λ p → unique _≟_ e p)
... | no n = iso (λ j → inr (to rest j)) back (from-to rest) forth
  where
  rest = positions _≟_ v ws
  back : v ∈ (w ∷ ws) → Fin (count _≟_ v ws)
  back (inl e) = ⊥-elim (n e)
  back (inr m) = from rest m
  forth : (m : v ∈ (w ∷ ws)) → inr (to rest (back m)) ≡ m
  forth (inl e) = ⊥-elim (n e)
  forth (inr m) = cong inr (to-from rest m)
