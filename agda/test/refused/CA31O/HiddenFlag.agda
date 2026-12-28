{-# OPTIONS --safe --cubical-compatible #-}

-- A page in the middle that denies the rows behind it, offered as one that passes, because the joined page is right.
-- expect: UnequalTerms
-- because: wrong wrong-more !=
module CA31O.HiddenFlag where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA29O.Page
open import CA29O.Controls using (want ; of-search)
open import CA31O.Sequence
open import CA31O.Controls

with-second : Page → Opened
with-second h = begun 5 0 ((1 , of-search 5 0 1) ∷ (1 , h) ∷ (1 , of-search 5 2 1) ∷ [])

accepted : with-second (of-search 5 1 1) ≡ opened ((one ∷ []) then ((two ∷ []) then ((three ∷ []) then ends (at 5 0 3 3 false cut))))
accepted = refl

refused′ : with-second lying ≡ opened ((one ∷ []) then ((two ∷ []) then ((three ∷ []) then ends (at 5 0 3 3 false cut))))
refused′ = refl
