{-# OPTIONS --safe --cubical-compatible #-}

-- The length of a text within its own limit, taken for enough input for all texts.
-- expect: UnequalTerms
-- because: out-of-input != opened 1 3 of type Seen small
module CA25I.InputPerText where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import Saved.Controls using (small)
open import CA25I.Desk
open import CA25I.Controls

twice : List (Command small)
twice = opens list (at-number 3) ∷ opens list (at-number 3) ∷ []

accepted : from 9 (long 3 + long 3) twice ≡ (opened 0 3 , (0 , long 3)) ∷ (opened 1 3 , (0 , long 3)) ∷ []
accepted = refl

refused′ : from 9 (long 3) twice ≡ (opened 0 3 , (0 , long 3)) ∷ (opened 1 3 , (0 , long 3)) ∷ []
refused′ = refl
