{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29O: a page that stops before its length, though a further row is there. That it says
-- so itself doesn't help: it has to be full, or the last one.
-- expect: UnequalTerms
-- because: just too-short != nothing
module CA29O.ShortPage where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA29O.Page

accepted : verdict (asks 0 4 4 2 5 0 1) (page (asks 0 4 4 2 5 0 1) ((4 , 0) ∷ []) 1 true cut) ≡ nothing
accepted = refl

wrong : verdict (asks 0 4 4 2 5 0 2) (page (asks 0 4 4 2 5 0 2) ((4 , 0) ∷ []) 1 true cut) ≡ nothing
wrong = refl
