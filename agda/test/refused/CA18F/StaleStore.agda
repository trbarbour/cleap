{-# OPTIONS --safe --cubical-compatible #-}

-- A side needs its own store. With that of the parent it doesn't correspond to the list.
-- expect: UnequalTerms
-- because: decided j δ != decided j ((i , false) ∷ δ)
module CA18F.StaleStore where

open import Kics.Base
open import Kics.Runtime
open import CA11C.Compressed using (Trie; put)
open import CA11C.Agreement using (_≃_; left-successor)

accepted : (t : Trie Bool) (δ : Decisions) → t ≃ δ → (i : ID) → put i false t ≃ ((i , false) ∷ δ)
accepted = left-successor

refused : (t : Trie Bool) (δ : Decisions) → t ≃ δ → (i : ID) → t ≃ ((i , false) ∷ δ)
refused t δ a i = a
