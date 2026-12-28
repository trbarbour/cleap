{-# OPTIONS --safe --cubical-compatible #-}

-- An accepted text as the claim that nothing was read before. It says where the reader comes by, after three answers.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA32I.History where

open import Kics.Base
open import CA22B.Text using (write)
open import CA31I.Exact using (state-at)
open import CA32I.Controls
open import CA32I.Saved

restored : Refusal ⊎ Here free 5 [] → Maybe (Here free 5 [])
restored (inl _) = nothing
restored (inr s) = just s

accepted : restored (restore free 5 [] (write by-hand)) ≡ state-at 5 [] (meaning free) 3
accepted = refl

refused : restored (restore free 5 [] (write by-hand)) ≡ state-at 5 [] (meaning free) 0
refused = refl
