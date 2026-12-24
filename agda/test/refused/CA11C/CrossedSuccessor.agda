{-# OPTIONS --safe --cubical-compatible #-}

-- The state of one side isn't related to the list of the other side, though both come
-- from related parents.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA11C.CrossedSuccessor where

open import Kics.Base
open import Kics.Runtime
open import CA11C.Compressed
open import CA11C.Agreement

right-side : (t : Trie Bool) (δ : Decisions) → t ≃ δ → (i : ID) → put i true t ≃ ((i , true) ∷ δ)
right-side t δ s i = right-successor t δ s i

crossed : (t : Trie Bool) (δ : Decisions) → t ≃ δ → (i : ID) → put i true t ≃ ((i , false) ∷ δ)
crossed t δ s i = right-successor t δ s i
