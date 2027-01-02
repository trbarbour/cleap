{-# OPTIONS --safe --cubical-compatible #-}

module CA39F.Controls where

open import Kics.Base
open import CA13H.Language using (_is_ ; _≐_)
open import CA27F.Union using (Block ; block)
open import CA29D.Forest using (Family)
open import CA39F.Select
open import CA39F.Count

bit : Bool → Block 1
bit b = block 1 (tt , inl tt) (inl tt is b ∷ [])

two : Family (Block 1) 2
two = (tt , bit false) , bit true

first : select two ≡ just (inl tt , (bit false ∷ []) , bit true ∷ [])
first = refl

both : Block 1
both = block 1 (tt , inl tt) []

spans : select (two , both) ≡ nothing
spans = refl

hidden : Bool → Block 1
hidden b = block 2 (tt , inl tt) (inl tt ≐ inr (inl tt) ∷ inr (inl tt) is b ∷ [])

alias : select ((tt , hidden true) , hidden false) ≡ nothing
alias = refl

duplicate : select (two , bit false) ≡ just (inl tt , (bit false ∷ bit false ∷ []) , bit true ∷ [])
duplicate = refl

answer : run two 0 [] ≡ 2 ∷ 2 ∷ 0 ∷ []
answer = refl
