{-# OPTIONS --safe --cubical-compatible #-}

-- The right side's store isn't related to the left side's decisions.
-- expect: UnequalTerms
-- because: true != false
module CA13B.CrossedSides where

open import Kics.Base
open import Kics.Runtime
open import CA11C.Compressed using (Trie; put)
open import CA11C.Agreement using (_≃_; right-successor)
open import CA11F.Machine as L using ()
open import CA13B.Machine
open import CA13B.Simulation

accepted : {A : Set} (n : Nat) (t : Trie Bool) (δ : Decisions) → t ≃ δ → (i : ID) (r : Tree A)
         → (item n (put i true t) r ∷ []) ∼ (L.item n ((i , true) ∷ δ) r ∷ [])
accepted n t δ a i r = refl , right-successor t δ a i , refl , tt

refused : {A : Set} (n : Nat) (t : Trie Bool) (δ : Decisions) → t ≃ δ → (i : ID) (r : Tree A)
        → (item n (put i true t) r ∷ []) ∼ (L.item n ((i , false) ∷ δ) r ∷ [])
refused n t δ a i r = refl , right-successor t δ a i , refl , tt
