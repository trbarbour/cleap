{-# OPTIONS --safe --cubical-compatible #-}

-- The state of one side isn't related to the list of the other side, though both come
-- from related parents.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA10D.CrossedSuccessor where

open import Kics.Base
open import Kics.Runtime
open import CA10D.Trie
open import CA10D.Agreement

right-side : {t : Trie Bool} {δ : Decisions} → t ≃ δ → (i : ID) → put i true t ≃ ((i , true) ∷ δ)
right-side s i = right-successor s i

crossed : {t : Trie Bool} {δ : Decisions} → t ≃ δ → (i : ID) → put i true t ≃ ((i , false) ∷ δ)
crossed s i = right-successor s i
