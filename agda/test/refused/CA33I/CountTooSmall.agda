{-# OPTIONS --safe --cubical-compatible #-}

-- Two places behind the number 1. The first one alone could be read, and the second is extra data.
-- expect: UnequalTerms
-- because: inl malformed !=
module CA33I.CountTooSmall where

open import Kics.Base
open import CA22B.Text using (write)
open import CA32I.Controls using (fork)
open import CA33I.Controls
open import CA33I.Together

first-alone : Unfit ⊎ List (Maybe (List (List Bool)))
first-alone = inr (just ((true ∷ false ∷ []) ∷ (true ∷ []) ∷ []) ∷ [])

accepted : rests fork 5 [] (write (fork-header ++ 1 ∷ left)) ≡ first-alone
accepted = refl

refused : rests fork 5 [] (write (fork-header ++ 1 ∷ (left ++ right))) ≡ first-alone
refused = refl
