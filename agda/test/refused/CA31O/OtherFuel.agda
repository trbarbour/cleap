{-# OPTIONS --safe --cubical-compatible #-}

-- An empty page after the last row, for another fuel. But for its label it is the right one.
-- expect: UnequalTerms
-- because: wrong other-question != [] then ends (at 5 0 4 3 false cut)
module CA31O.OtherFuel where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA29O.Page
open import CA29O.Controls using (want ; of-search)
open import CA31O.Sequence
open import CA31O.Controls

last-empty : Page → Opened
last-empty h = begun 5 0 ((3 , of-search 5 0 3) ∷ (1 , h) ∷ [])

accepted : last-empty (of-search 5 3 1) ≡ opened ((one ∷ two ∷ three ∷ []) then ([] then ends (at 5 0 4 3 false cut)))
accepted = refl

refused′ : last-empty (of-search 4 3 1) ≡ opened ((one ∷ two ∷ three ∷ []) then ([] then ends (at 5 0 4 3 false cut)))
refused′ = refl
